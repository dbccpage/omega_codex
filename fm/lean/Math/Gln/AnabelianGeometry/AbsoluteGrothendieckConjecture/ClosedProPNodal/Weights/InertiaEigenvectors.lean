import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem weightCondition_of_inertia_eigenvectors (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hπ : Continuous π) (hP : ProP p π.ker)
    (hFr : Surf p (⊤ : Subgroup π.ker)) (hO : IsSectionConjOverInertia p π ρ)
    (h : ∀ V : Subgroup π.ker, IsOpen (V : Set π.ker) → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
        {ψ : V → ℂ_[p] | ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ isCyclotomicEigenHom p ρ V H w ψ}) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V hVo φ hφ
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨H, hHo, hdec⟩ := h V hVo
  refine Submodule.span_le.2 ?_ (hdec φ hφ)
  rintro ψ ⟨k, hk, hψ⟩
  obtain ⟨O, hOo, hOe⟩ := inertiaExtension_O π hπ ρ hO V hVo H hHo
  have hcont : Continuous fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker)) =
        fun q => q.1 * (q.2 : E) * q.1⁻¹ := funext fun q => MulAut.conjNormal_apply _ _
    rw [this]
    exact (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv
  refine inertia_eigenvector_mem_span (Γ.subtype.comp π) (continuous_subtype_val.comp hπ) MulAut.conjNormal hcont V hVo
    (NodalSurfaceGroup.NodalGraphOfGroups.finiteDimensional_continuousHom_open p hP hFr V hVo) O hOo k ψ hψ.1 (fun σ hσ _ hI u hu => ?_) _ ?_
  · obtain ⟨τ, f, hτ, hτe, hf, hc⟩ := hOe σ hσ hI
    have h1 : ρ τ (u : π.ker) ∈ V := by
      rw [hc] at hu
      have := V.mul_mem (V.mul_mem (V.inv_mem hf) hu) hf
      rwa [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at this
    have e1 : ψ ⟨ρ τ (u : π.ker), h1⟩ =
        GaussFieldAbelConverse.zc p ((padicCyclotomicChar ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
          (((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ u) := hψ.2 τ hτ u h1
    have e2 : (⟨MulAut.conjNormal σ (u : π.ker), hu⟩ : V) = ⟨f, hf⟩ * ⟨ρ τ (u : π.ker), h1⟩ * (⟨f, hf⟩ : V)⁻¹ :=
      Subtype.ext (hc u)
    rw [e2, additive_map_conj_eq₃ _ hψ.1.2, e1, zc_padicCyclotomicChar_zpow, hτe]
    rfl
  · rintro φ' hφ' ⟨U, hUo, hU⟩
    refine ⟨hφ', k, U, hk, hUo, fun e he u y hy => ?_⟩
    have : y = MulAut.conjNormal e (u : π.ker) := Subtype.ext (by rw [hy, MulAut.conjNormal_apply])
    subst this
    exact hU e he u

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
