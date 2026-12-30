import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hom_to_padicComplex_conj_eq {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {ψ : V → ℂ_[p]}
    (h : isContinuousHomToCp p V ψ) (a b : V) : ψ (a * b * a⁻¹) = ψ b := by
  have h1 := h.2 (a * b * a⁻¹) a
  rw [inv_mul_cancel_right, h.2 a b, add_comm] at h1
  exact (add_right_cancel h1).symm

theorem extensionHypothesisOfSection_holds : ExtensionHypothesisOfSection p := by
  rintro Γ G3 H0 E _ _ _ _ _ _ F _ _ _ _ _ _ π j ρ3 ρ hπ ⟨hG, hj, s, hs, hπs, hρ⟩ hA hT h01 V hV φ hφ
  have hjs : Continuous j.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := j.toEquiv) hj
  let V' : Subgroup F := V.comap j.toMonoidHom
  have hV' : IsOpen (V' : Set F) := hV.preimage hj
  let m : V →* V' := (j.symm.toMonoidHom.comp V.subtype).codRestrict V' fun u => by
    show j (j.symm u) ∈ V
    rw [j.apply_symm_apply]
    exact u.2
  let m' : V' →* V := (j.toMonoidHom.comp V'.subtype).codRestrict V fun u => u.2
  have hm : Continuous m := (hjs.comp continuous_subtype_val).subtype_mk _
  have hm' : Continuous m' := (hj.comp continuous_subtype_val).subtype_mk _
  have h1 := hT V' hV' (fun u => φ (m' u)) ⟨hφ.1.comp hm', fun a b => (congrArg φ (map_mul m' a b)).trans (hφ.2 _ _)⟩
  have h2 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] m) h1
  have h3 : LinearMap.funLeft ℂ_[p] ℂ_[p] m (fun u => φ (m' u)) = φ :=
    funext fun u => congrArg φ (Subtype.ext (j.apply_symm_apply u))
  rw [h3] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨ψ, ⟨a1, k, H, a2, a3⟩, rfl⟩
  by_cases h0 : ψ = 0
  · rw [h0, map_zero]
    exact Submodule.zero_mem _
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := by
    have : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G3 : Set (padicAbsGaloisGroup p)) := Set.ext hA.2.2.1
    rw [this]
    exact hG.preimage continuous_subtype_val
  have hk : k = 0 ∨ k = 1 := by
    refine h01 V' (H.subgroupOf (padicInertiaSubgroup p) ⊓ H0) k ψ hV' ((a2.preimage continuous_subtype_val).inter hH0)
      inf_le_right h0 ⟨a1, fun σ hσ u h => ?_⟩
    obtain ⟨hu, e⟩ := a3 ⟨_, (hA.2.2.1 σ).1 σ.2⟩ hσ.1 u
    have e1 : ρ3 ⟨_, (hA.2.2.1 σ).1 σ.2⟩ = ρ σ := hA.2.2.2 σ _ rfl
    refine (congrArg ψ (Subtype.ext (congrArg (fun f : MulAut F => f u) e1.symm))).trans (e.trans ?_)
    exact congrArg (· * _) (W71.Ex.cyclotomicCharPow_eq_chi_zpow p (σ : padicInertiaSubgroup p) k).symm
  obtain ⟨W, w1, w2⟩ := isOpen_induced_iff.1 hV
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w1
    (show ((1 : π.ker) : E) ∈ W from (Set.ext_iff.1 w2 1).2 V.one_mem)
  let H2 : Subgroup (padicAbsGaloisGroup p) := (N.toSubgroup.comap s).map G3.subtype ⊓ H
  have hH2 : IsOpen (H2 : Set (padicAbsGaloisGroup p)) :=
    (hG.isOpenEmbedding_subtypeVal.isOpenMap _ (N.isOpen.preimage hs)).inter a2
  refine Submodule.subset_span ⟨⟨a1.1.comp hm, fun a b => (congrArg ψ (map_mul m a b)).trans (a1.2 _ _)⟩, k,
    N.toSubgroup ⊓ H2.comap (Γ.subtype.comp π), hk,
    N.isOpen.inter (hH2.preimage (continuous_subtype_val.comp hπ)), ?_⟩
  rintro e ⟨b1, ⟨σ, b2, b3⟩, b4⟩ u y hy
  have b3' : (σ : padicAbsGaloisGroup p) = π e := b3
  have hv0 : e * (s σ)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact Subtype.ext (b3'.symm.trans (hπs σ).symm)
  have hv : (⟨_, hv0⟩ : π.ker) ∈ V := (Set.ext_iff.1 w2 _).1 (hN (N.toSubgroup.mul_mem b1 (N.toSubgroup.inv_mem b2)))
  obtain ⟨hu, c1⟩ := a3 σ (b3' ▸ b4) (m u)
  have c2 : y = ((⟨_, hv⟩ * m' ⟨_, hu⟩ * ⟨_, hv⟩⁻¹ : V) : π.ker) := Subtype.ext (by
    show _ = e * (s σ)⁻¹ * (j (ρ3 σ (j.symm u)) : π.ker) * (e * (s σ)⁻¹)⁻¹
    rw [hy, hρ, j.apply_symm_apply]
    group)
  subst c2
  refine ⟨Subtype.coe_prop _, ?_⟩
  show ψ (m (⟨_, hv⟩ * m' ⟨_, hu⟩ * ⟨_, hv⟩⁻¹)) = _ * _ • ψ (m u)
  rw [map_mul, map_mul, map_inv, hom_to_padicComplex_conj_eq a1, ← b3', ← c1]
  exact congrArg ψ (Subtype.ext (j.symm_apply_apply _))

end
end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
