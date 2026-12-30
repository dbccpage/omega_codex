import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
open AbsoluteGrothendieck.L0 (chi)
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (h : H1 ≤ H0)
  (ρ : H0 →* MulAut F)

theorem inertia_action_comp_inclusion (hA : isJointlyContinuousAction p H0 F ρ) : isJointlyContinuousAction p H1 F (ρ.comp (Subgroup.inclusion h)) :=
  Continuous.comp (g := fun q : H0 × F => ρ q.1 q.2) (f := fun q : H1 × F => (Subgroup.inclusion h q.1, q.2)) hA
    ((((continuous_subtype_val.subtype_mk _ : Continuous (Subgroup.inclusion h))).comp continuous_fst).prodMk
      continuous_snd)

theorem inertia_action_condition_comp_inclusion_of_isOpen (ho : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hG : openSubgroupHomologyHodgeTate p H0 F ρ) :
    openSubgroupHomologyHodgeTate p H1 F (ρ.comp (Subgroup.inclusion h)) := by
  intro U hU
  obtain ⟨H, a1, -, a3, a4⟩ := hG U hU
  refine ⟨H ⊓ H1, a1.inter ho, inf_le_right, fun σ hσ u => a3 (Subgroup.inclusion h σ) hσ.1 u, fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, k, b1, b2⟩ := a4 φ hφ
  exact ⟨n, c, ψ, k, fun i => ⟨(b1 i).1, fun σ hσ u hu => (b1 i).2 (Subgroup.inclusion h σ) hσ.1 u hu⟩, b2⟩

theorem hasHodgeTateMetabelianJets_comp_inclusion (ho : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hJ : UniformWeights.HasHodgeTateMetabelianJets p ρ) :
    UniformWeights.HasHodgeTateMetabelianJets p (ρ.comp (Subgroup.inclusion h)) := by
  intro V hV hVo j
  obtain ⟨H, a1, -, a3⟩ := hJ V hV hVo j
  refine ⟨H ⊓ H1, a1.inter ho, inf_le_right, fun f hf => Submodule.span_mono ?_ (a3 f hf)⟩
  rintro f' ⟨b1, k, b2⟩
  exact ⟨b1, k, fun σ hσ y => b2 (Subgroup.inclusion h σ) hσ.1 y⟩

theorem weights_zero_one_of_comp_inclusion (ho : IsOpen (H1 : Set (padicInertiaSubgroup p))) (hW : OnlyWeightsZeroOne p (ρ.comp (Subgroup.inclusion h))) : OnlyWeightsZeroOne p ρ := by
  intro V H k φ a1 a2 _ a4 a5
  exact hW V (H ⊓ H1) k φ a1 (a2.inter ho) inf_le_right a4
    ⟨a5.1, fun σ hσ u hu => a5.2 (Subgroup.inclusion h σ) hσ.1 u hu⟩
end

theorem weightCondition_of_free_of_weights_zero_one {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker)
    (hπ : Continuous π) (hP : ProP p π.ker) (hFr : IsFreeProP p (⊤ : Subgroup π.ker)) (hO : IsSectionConjOverInertia p π ρ)
    (hG1 : openSubgroupHomologyHodgeTate p (InertiaOfOpenSubgroup p Γ) π.ker ρ) (hW : OnlyWeightsZeroOne p ρ) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V hVo φ hφ
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨H, hHo, hHI, -, hdec⟩ := hG1 V hVo
  obtain ⟨m, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
  have e : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
    ext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  by_cases h0 : ψ i = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hk := hW V H (k i) (ψ i) hVo hHo hHI h0 (hψ i)
  obtain ⟨O, hOo, hOe⟩ := inertiaExtension_O π hπ ρ hO V hVo H hHo
  have hcont : Continuous fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker)) =
        fun q => q.1 * (q.2 : E) * q.1⁻¹ := funext fun q => MulAut.conjNormal_apply _ _
    rw [this]
    exact (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv
  refine inertia_eigenvector_mem_span (Γ.subtype.comp π) (continuous_subtype_val.comp hπ) MulAut.conjNormal hcont V hVo
    (CrossedProductExtension.InertiaSection.finiteDimensional_hc_of_freeP p hP hFr V hVo) O hOo (k i) (ψ i) (hψ i).1 (fun σ hσ _ hI u hu => ?_) _ ?_
  · obtain ⟨τ, f, hτ, hτe, hf, hc⟩ := hOe σ hσ hI
    have h1 : ρ τ (u : π.ker) ∈ V := by
      rw [hc] at hu
      have := V.mul_mem (V.mul_mem (V.inv_mem hf) hu) hf
      rwa [mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at this
    have e1 : ψ i ⟨ρ τ (u : π.ker), h1⟩ =
        GaussFieldAbelConverse.zc p ((padicCyclotomicChar ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ k i : ℤ_[p]ˣ) : ℤ_[p]) *
          (((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ i u) := (hψ i).2 τ hτ u h1
    have e2 : (⟨MulAut.conjNormal σ (u : π.ker), hu⟩ : V) = ⟨f, hf⟩ * ⟨ρ τ (u : π.ker), h1⟩ * (⟨f, hf⟩ : V)⁻¹ :=
      Subtype.ext (hc u)
    rw [e2, additive_map_conj_eq₃ _ (hψ i).1.2, e1, zc_padicCyclotomicChar_zpow, hτe]
    rfl
  · rintro φ' hφ' ⟨U, hUo, hU⟩
    refine ⟨hφ', k i, U, hk, hUo, fun e he u y hy => ?_⟩
    have : y = MulAut.conjNormal e (u : π.ker) := Subtype.ext (by rw [hy, MulAut.conjNormal_apply])
    subst this
    exact hU e he u

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.WeightsFromJets
