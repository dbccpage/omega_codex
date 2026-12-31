import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.WeightCondition.InertiaSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.WeightZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateJetWeights

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.WeightCondition₂
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
open AbsoluteGrothendieck.L0 (chi)

section
variable {p : ℕ} [Fact p.Prime] {Γ Γ3 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem exists_conjNormal_eq_conj_inertia_action (π : E →* Γ) (hπ : Continuous π) (ρ : InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) (hO : OvI p π Γ3 ρ)
    (V : Subgroup π.ker) (hVo : IsOpen (V : Set π.ker)) (H : Subgroup (padicInertiaSubgroup p))
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ O : Subgroup E, IsOpen (O : Set E) ∧
      ∀ e ∈ O, (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ∃ (τ : InertiaOfOpenSubgroup p Γ3) (f : π.ker), (τ : padicInertiaSubgroup p) ∈ H ∧
        ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = π e ∧ f ∈ V ∧
        ∀ u : π.ker, MulAut.conjNormal e u = f * ρ τ u * f⁻¹ := by
  obtain ⟨h3, -, s, hsc, hs, hρ⟩ := hO
  let C : Subgroup E := (padicInertiaSubgroup p ⊓ Γ3).comap (Γ.subtype.comp π)
  let τ : C → InertiaOfOpenSubgroup p Γ3 := fun e => ⟨⟨π e, e.2.1⟩, e.2.2⟩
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
  have hU3 : IsOpen {e : E | (π e : padicAbsGaloisGroup p) ∈ Γ3} := h3.preimage (continuous_subtype_val.comp hπ)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter hU3)
    ⟨h1, by simp⟩
  refine ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen, fun e he h0 => ?_⟩
  have h : e ∈ C := ⟨h0, (hN he).2⟩
  have hm : (⟨e, h⟩ : C) ∈ (Subtype.val ⁻¹' U : Set C) := (hN he).1
  rw [hUW] at hm
  refine ⟨τ ⟨e, h⟩, f ⟨e, h⟩, hm.1, rfl, hm.2, fun u => Subtype.ext ?_⟩
  rw [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ]
  show _ = e * (s (τ ⟨e, h⟩))⁻¹ * _ * (e * (s (τ ⟨e, h⟩))⁻¹)⁻¹
  group

theorem weightCondition_of_galHypS_of_weights_zero_one (π : E →* Γ) (hπ : Continuous π) (ρ : InertiaOfOpenSubgroup p Γ3 →* MulAut π.ker) (hO : OvI p π Γ3 ρ)
    (hS : GalHypS p (InertiaOfOpenSubgroup p Γ3) π.ker ρ) (hW : OnlyWeightsZeroOne p ρ) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  intro V hVo φ hφ
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨H, hHo, hHI, -, hdec⟩ := hS.2.2.2.2.2 V hVo
  obtain ⟨m, c, ψ, k, hψ, rfl⟩ := hdec φ hφ
  have e : (fun u => ∑ i, c i * ψ i u) = ∑ i, c i • ψ i := by
    ext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  by_cases h0 : ψ i = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hk := hW V H (k i) (ψ i) hVo hHo hHI h0 (hψ i)
  obtain ⟨O, hOo, hOe⟩ := exists_conjNormal_eq_conj_inertia_action π hπ ρ hO V hVo H hHo
  have hcont : Continuous fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun q : E × π.ker => (MulAut.conjNormal q.1 q.2 : π.ker)) =
        fun q => q.1 * (q.2 : E) * q.1⁻¹ := funext fun q => MulAut.conjNormal_apply _ _
    rw [this]
    exact (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst.inv
  refine inertia_eigenvector_mem_span (Γ.subtype.comp π) (continuous_subtype_val.comp hπ) MulAut.conjNormal hcont V hVo
    (AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hS V hVo) O hOo (k i) (ψ i) (hψ i).1 (fun σ hσ _ hI u hu => ?_) _ ?_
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

theorem weightCondition_of_hodgeTate_jets (p : ℕ) [Fact p.Prime] : WeightOfHodgeTateJetsNonsplit p := by
  intro hp Γ E _ _ _ _ _ _ π g a b _ hπ _ hP hS hH ⟨Γ3, ρ, hO, hG, hT⟩ hN
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have h1 : GalHypS p (InertiaOfOpenSubgroup p Γ3) π.ker ρ :=
    ⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hO.1, hP, ⟨g, a, b, hS⟩, inertia_action_hypotheses_of_section π ρ hO, hG⟩
  have h5 := inertia_secondHomology_cyclotomic_of_extension π ρ hO hH
  obtain ⟨-, ⟨s, -, -, -, -, hs⟩, -⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.weightTheoremNoStableClass_holds p _ _ ρ g a b h1 hS h5
    (noStableProcyclicClass_of_noStableNoncuspidalClass π hπ ρ hO ⟨h1, hS, h5⟩ hN)
  exact weightCondition_of_galHypS_of_weights_zero_one π hπ ρ hO h1 (AbsoluteGrothendieck.HodgeTateJetWeights.weightCondition_metabelianJets p _ _ ρ g a b s ⟨h1, hS, h5, hs⟩ hT)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.WeightCondition₂
