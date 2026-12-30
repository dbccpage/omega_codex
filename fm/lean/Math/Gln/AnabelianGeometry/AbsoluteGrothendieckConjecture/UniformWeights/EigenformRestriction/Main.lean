import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.RetractExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.EigenformLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.OpenRetract

namespace AbsoluteGrothendieck.UniformWeights.EigenformRestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.UniformWeights.Jet AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cycleJetCondition_passesToClosedSubgroups (hI : Ind_Cut p) : ConditionPassesToClosedSubgroups p (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ D ρ1 hG hD hFr he hJ V hV m φ w hl hφ j
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hP := hG.2.2.1
  have hPD := proP_subgroup_of_proP p hP D
  have hA : isJointlyContinuousAction p H0 D ρ1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := le_rfl) ρ1 he hG.2.2.2.2.1
  have hVf := OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D hPD hFr V hV
  have hGc : IsClosed ((V.map D.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact ((V.isClosed_of_isOpen hV).isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, hGU, π, hUo, -, hπ, hπ1⟩ := ProPTreeDecomposition.FreeSystemCharacters.finiteRankClosedSubgroupRetract_holds p F hP hG.2.2.2.1 (V.map D.subtype) ⊤ hGc (by simp)
    le_top (finiteDimensional_modPHom_map_of_freeP p V hVf)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hUo).isCompact
  have hle : ∀ u : V, ((u : D) : F) ∈ U := fun u => hGU ⟨u, u.2, rfl⟩
  let ι : V →* U := MonoidHom.mk' (fun u => ⟨_, hle u⟩) fun _ _ => rfl
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let dn : V.map D.subtype →* V := MonoidHom.mk' (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype V) fun _ _ => rfl
  have hdn : Continuous dn := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hri : ∀ v, (dn.comp π) (ι v) = v := fun v => congrArg dn (hπ1 ⟨v, v, v.2, rfl⟩)
  obtain ⟨H2, h2o, h2, -, hdec⟩ := hG.2.2.2.2.2 U hUo
  obtain ⟨H3, h3o, h30, hK3⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ1 hG.2.1 hA V hV
  have hlift : ∀ i, ∃ χ : U → ℂ_[p], χ ∈ HomsOfWeight₂ p ρ U (w i) ∧ ∀ u : V, χ (ι u) = φ i u := by
    intro i
    obtain ⟨Hi, hio, hi0, hE⟩ := (hφ i).2
    obtain ⟨n, c, ψ, k, hψ, e⟩ := hdec (fun u => φ i (dn (π u)))
      ⟨hE.1.1.comp (hdn.comp hπ), fun u v => by simp only [map_mul]; exact hE.1.2 _ _⟩
    have ho : IsOpen ((H2 ⊓ H3 ⊓ Hi : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
      rw [Subgroup.coe_inf, Subgroup.coe_inf]
      exact (h2o.inter h3o).inter hio
    obtain ⟨χ, h1, h4⟩ := exists_eigenform_restrict_eq p hG.1 ρ ρ1 he hle ho (inf_le_right.trans hi0) (fun σ hσ => hK3 σ hσ.1.2)
      (k0 := w i) (φ := φ i) ⟨hE.1, fun σ hσ => hE.2 σ hσ.2⟩ c ψ k
      (fun l => ⟨(hψ l).1, fun σ hσ => (hψ l).2 σ hσ.1.1⟩)
      (fun u => (congrArg (φ i) (hri u)).symm.trans (congrFun e (ι u)))
    exact ⟨χ, ⟨_, ho, inf_le_right.trans hi0, h1⟩, h4⟩
  choose χ hχ hχr using hlift
  have hχh : ∀ i, isContinuousHomToCp p U (χ i) := fun i => (hχ i).choose_spec.2.2.1
  have hχl : LinearIndependent ℂ_[p] χ := LinearIndependent.of_comp (LinearMap.funLeft ℂ_[p] ℂ_[p] ι) (by
    have : (LinearMap.funLeft ℂ_[p] ℂ_[p] ι) ∘ χ = φ := funext fun i => funext (hχr i)
    rw [this]
    exact hl)
  obtain ⟨H, hH, hH0, hK, hsp⟩ := hJ U hUo m χ w hχl (fun i => ⟨(hφ i).1, hχ i⟩) j
  have hK1 : actionPreservesSubgroup p ρ1 (H ⊓ H3) V := fun σ hσ => hK3 σ hσ.2
  obtain ⟨R, a, ha⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hP hG.2.2.2.1 U hUo
  obtain ⟨k, y, hy⟩ := hVf
  refine ⟨H ⊓ H3, by rw [Subgroup.coe_inf]; exact hH.inter h3o, inf_le_left.trans hH0, hK1, fun f hf => ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_isLeafJetFunctional_extend_of_retract p hI hG.1 (proP_subgroup_of_proP p hP U) (proP_subgroup_of_proP p hPD V) ha hy ι hι (dn.comp π)
    (hdn.comp hπ) hri χ (fun i => (hχh i).1) (fun i => (hχh i).2) φ hχr hl f hf
  have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] ι) (hsp g hg)
  have e2 : LinearMap.funLeft ℂ_[p] ℂ_[p] ι g = f := funext hgf
  rw [e2] at h1
  refine Submodule.span_mono ?_ h1
  have hc : ∀ i, ∃ c : ℂ_[p], ∀ v, RingHom.id ℂ_[p] (χ i (ι v)) = c * φ i v :=
    fun i => ⟨1, fun v => by rw [one_mul]; exact hχr i v⟩
  rintro _ ⟨g', ⟨hg', k', hk⟩, rfl⟩
  refine ⟨isLeafJetFunctional_comp p χ φ ι hι (RingHom.id _) continuous_id hc j g' hg', k', fun σ hσ => ?_⟩
  refine (congrArg (· ∈ PolynomialFunctionAlgebra p φ) (funext fun v => ?_)).mp (map_comp_mem_polynomialFunctionAlgebra p χ φ ι (RingHom.id _) hc _ (hk σ hσ.1))
  have e : (⟨ρ σ (ι v), (hK σ hσ.1 _).2 (ι v).2⟩ : U) = ι ⟨ρ1 σ v, (hK1 σ hσ v).2 v.2⟩ :=
    Subtype.ext (he σ v).symm
  exact congrArg (fun z => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (g' z) - cyclotomicCharPow p σ k' * g' (ι v)) e

end
end AbsoluteGrothendieck.UniformWeights.EigenformRestriction
