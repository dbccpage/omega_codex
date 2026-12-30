import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.ConjugationCoordinates

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nr_exist_top {Γ : Type} [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)}
    (hS : SurfSys p ⊤ g a b) (c : Fin (g + g) → ℤ_[p]) :
    ∃ m : Γ → ℤ_[p], IsContinuousHomKilling p ⊤ ⊥ m ∧ ∀ j, m (nr_ab a b j) = c j := by
  obtain ⟨lam, hlam, hv⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => c (Fin.castAdd g i)) (fun i => c (Fin.natAdd g i)))
  refine ⟨lam, ⟨hlam, fun y hy => ?_⟩, fun j => ?_⟩
  · rw [Subgroup.mem_bot] at hy; rw [hy]; exact isHom_map_one₂ p hlam
  · induction j using Fin.addCases with
    | left i => rw [nr_ab_left]; exact hv (.inl i)
    | right i => rw [nr_ab_right]; exact hv (.inr i)

theorem nr_ext_top {Γ : Type} [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)}
    (hS : SurfSys p ⊤ g a b) : nr_Ext p (⊤ : Subgroup Γ) ⊥ (nr_ab a b) := by
  intro l l' hl hl' he y _
  have := isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p hS) hl.1 hl'.1 (fun i => by
    cases i with
    | inl i => have := he (Fin.castAdd g i); rw [nr_ab_left] at this; exact this
    | inr i => have := he (Fin.natAdd g i); rw [nr_ab_right] at this; exact this)
  exact this y trivial

theorem nr_bij_compl {M M' : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M']
    [Module ℤ_[p] M'] (B : LinearMap.BilinForm ℤ_[p] M) (hB : Function.Bijective B)
    (Ψ : M' ≃ₗ[ℤ_[p]] M) : Function.Bijective (B.compl₁₂ Ψ.toLinearMap Ψ.toLinearMap) := by
  constructor
  · intro s s' h
    apply Ψ.injective
    apply hB.1
    apply LinearMap.ext
    intro v
    have := LinearMap.congr_fun h (Ψ.symm v)
    simpa [LinearMap.compl₁₂_apply] using this
  · intro φ
    obtain ⟨u, hu⟩ := hB.2 (φ ∘ₗ Ψ.symm.toLinearMap)
    refine ⟨Ψ.symm u, LinearMap.ext fun t => ?_⟩
    have := LinearMap.congr_fun hu (Ψ t)
    simpa [LinearMap.compl₁₂_apply] using this

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
