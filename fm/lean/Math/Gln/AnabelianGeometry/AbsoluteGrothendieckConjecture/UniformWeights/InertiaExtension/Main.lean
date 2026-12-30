import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.ExtensionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.EigenvectorApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
open AbsoluteGrothendieck.L0 (chi)

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem additive_map_conj_eq₃ {V : Type} [Group V] (ψ : V → ℂ_[p]) (h : ∀ u v, ψ (u * v) = ψ u + ψ v) (f w : V) :
    ψ (f * w * f⁻¹) = ψ w := by
  have e := h (f * w * f⁻¹) f
  rw [inv_mul_cancel_right, h f w] at e
  linear_combination -e

theorem inertiaExtension_O (π : E →* Γ) (hπ : Continuous π) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ)
    (V : Subgroup π.ker) (hVo : IsOpen (V : Set π.ker)) (H : Subgroup (padicInertiaSubgroup p))
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ O : Subgroup E, IsOpen (O : Set E) ∧
      ∀ e ∈ O, (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ∃ (τ : InertiaOfOpenSubgroup p Γ) (f : π.ker), (τ : padicInertiaSubgroup p) ∈ H ∧
        ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = π e ∧ f ∈ V ∧
        ∀ u : π.ker, MulAut.conjNormal e u = f * ρ τ u * f⁻¹ := by
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  let C : Subgroup E := (padicInertiaSubgroup p).comap (Γ.subtype.comp π)
  let τ : C → InertiaOfOpenSubgroup p Γ := fun e => ⟨⟨π e, e.2⟩, (π e).2⟩
  have hτ : Continuous τ :=
    ((continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  have hk : ∀ e : C, (e : E) * (s (τ e))⁻¹ ∈ π.ker := fun e => by
    have : π (s (τ e)) = π e := Subtype.ext (hs (τ e))
    rw [MonoidHom.mem_ker, map_mul, map_inv, this, mul_inv_cancel]
  let f : C → π.ker := fun e => ⟨_, hk e⟩
  have hf : Continuous f := (continuous_subtype_val.mul (hsc.comp hτ).inv).subtype_mk _
  have hW : IsOpen {e : C | (τ e : padicInertiaSubgroup p) ∈ H ∧ f e ∈ V} :=
    (hHo.preimage (continuous_subtype_val.comp hτ)).inter (hVo.preimage hf)
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.mp hW
  have hτ1 : τ 1 = 1 := Subtype.ext (Subtype.ext (by simp [τ]))
  have h1 : (1 : E) ∈ U := by
    have : (1 : C) ∈ {e : C | (τ e : padicInertiaSubgroup p) ∈ H ∧ f e ∈ V} := by
      refine ⟨by rw [hτ1]; exact H.one_mem, ?_⟩
      have : f 1 = 1 := Subtype.ext (by simp [f, hτ1])
      rw [this]; exact V.one_mem
    rw [← hUW] at this; exact this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  refine ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen, fun e he h => ?_⟩
  have hm : (⟨e, h⟩ : C) ∈ (Subtype.val ⁻¹' U : Set C) := hN he
  rw [hUW] at hm
  refine ⟨τ ⟨e, h⟩, f ⟨e, h⟩, hm.1, rfl, hm.2, fun u => Subtype.ext ?_⟩
  rw [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ]
  show _ = e * (s (τ ⟨e, h⟩))⁻¹ * _ * (e * (s (τ ⟨e, h⟩))⁻¹)⁻¹
  group
end

variable (p : ℕ) [Fact p.Prime]

theorem inertiaExtension_holds : ExtensionWeightsOfInertiaSection p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x ρ hΓ hπ _ hP hMS hME hO hG1
  have hFr := CrossedProductExtension.InertiaSection.freeP_top_of_markSys p hMS
  refine ⟨⟨⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ, hP, hFr, CrossedProductExtension.InertiaSection.inertia_action_of_overI p π ρ hO, hG1⟩, hMS,
    CrossedProductExtension.InertiaSection.marked_of_overI p π ρ hO x hME⟩, fun hW V hVo φ hφ => ?_⟩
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

theorem localTheoremMarkedExtension_of_capping (J : ActionCondition₂ p) : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p → CappingForCondition p J → LocalTheoremMarkedExtension p J := by
  intro hT hC hp Γ E _ _ _ _ _ _ π g n α β x ρ hΓ hπ hs hP hMS hME hO hG1 hJ hNS
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨hM, hW⟩ := inertiaExtension_holds p hp Γ E π g n α β x ρ hΓ hπ hs hP hMS hME hO hG1
  have hN := (noStableClassPassesToInertia_holds p Γ E π ρ hΓ hπ hs hO).1 g n α β x hM hNS
  have hZ := cuspSupportOfNoStableClass_holds p _ _ ρ g n α β x hM hN
  exact hT hp Γ E π g n α β x hΓ hπ hs hP hMS hME (hW (hC _ _ ρ g n α β x hM hZ hJ)) hNS

end
end AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
