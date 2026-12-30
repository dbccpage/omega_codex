import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.CocycleProduct
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements


namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexGroupPresentation_of_section_twist_atEveryPrime (hS : SectionAtConjugateCusp p) (hI : HypothesesPassToTwistAtEveryPrime p) : VertexGroupPresentationAtEveryPrime p := by
  classical
  intro hSch hLink H0 F _ _ _ _ _ _ ρ D g n α β y hA ⟨hDc, descentField1, H1, h, f1, ρ1, ht, hM, hZ, hW⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hDc.isCompact
  have ho := hM.1.2.1
  have hsec : ∀ (k : Fin n) (v : D), ∃ c : H1 → D, Coc p ρ (topExt p f1 c) ∧
      TwistActsByCharacterPower p ρ (topExt p f1 c) (v * y k * (v : F)⁻¹) := by
    intro k v
    obtain ⟨c, ρ', hc, hm, hw, ⟨e, he, he1, hes⟩, -⟩ :=
      hS H1 D ρ1 n y ho hM.1.2.2.1 hM.1.2.2.2.2.1 hM.2.2 k v
    refine ⟨c, cocycle_topExt_of_twistOn p ho ht hc hm, D.subtype.comp e, continuous_subtype_val.comp he,
      by simp [he1], H1, ho, h, fun σ hσ => ?_⟩
    have h2 := top_ext_tw p ht hw σ hσ (v * y k * v⁻¹)
    rw [hes] at h2
    exact h2.symm
  refine ⟨?_, ?_⟩
  · rintro z ⟨k, v, hv, hz⟩
    obtain ⟨c, hc, hat⟩ := hsec k ⟨v, hv⟩
    exact ⟨_, hc, top_at_change p hA hat (hz ▸ CuspGroups₂.grp_self z)⟩
  let k0 : Fin n := ⟨0, hM.2.1.1⟩
  obtain ⟨c0, ρ0, hc0, hm0, hw0, hat0, -⟩ :=
    hS H1 D ρ1 n y ho hM.1.2.2.1 hM.1.2.2.2.2.1 hM.2.2 k0 1
  rw [one_mul, inv_one, mul_one] at hat0
  obtain ⟨hM0, hZ0, hW0⟩ := hI H1 D ρ1 g n α β y hM c0 ρ0 hc0 hm0 hw0
  have hT : IsOpen ((⊤ : Subgroup D) : Set D) := isOpen_univ
  have : CompactSpace (⊤ : Subgroup D) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hT).isCompact
  obtain ⟨g', m, α', β', x, hMS, hCO, hlast⟩ := hSch D g n α β y hM.1.2.2.1 hM.2.1 ⊤ hT k0
  obtain ⟨HG, h10, ρG, hρG, hM1, hZ1, hW1⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictionToOpenSubgroup_holds₃_atEveryPrime p H1 D ρ0 g n α β y hM0 ⊤ g' (m + 1) α' β' x hT hMS hCO
  obtain ⟨hi, hii⟩ := hLink HG _ ρG g' (m + 1) α' β' x hM1 (hZ1 (hZ0.trans hZ)) (hW1 (hW0 hW))
  obtain ⟨e, hec, he1, heσ⟩ :=
    atCusp_res p ρ0 hM0.1.2.2.2.2.1 (y k0) hat0 ⊤ (x (Fin.last m)) hlast h10 ρG hρG
  let ι : (⊤ : Subgroup D) →* F := D.subtype.comp (⊤ : Subgroup D).subtype
  have hιc : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hιi : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hf0 := cocycle_topExt_of_twistOn p ho ht hc0 hm0
  have hcomp : ∀ (σ' : HG) (γ : (⊤ : Subgroup D)), ι (ρG σ' γ) =
      topExt p f1 c0 (⟨σ', h (h10 σ'.2)⟩ : H0) * ρ ⟨σ', h (h10 σ'.2)⟩ (ι γ) *
        (topExt p f1 c0 (⟨σ', h (h10 σ'.2)⟩ : H0))⁻¹ := by
    intro σ' γ
    have h2 := top_ext_tw p ht hw0 ⟨σ', h (h10 σ'.2)⟩ (h10 σ'.2) γ
    exact (congrArg Subtype.val (hρG σ' γ)).trans h2
  refine ⟨HG, (⊤ : Subgroup D), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ρG, g', m, α', β', x, e, ι, topExt p f1 c0,
    ⟨hM1.1.1, hM1.1.2.1, hM1.1.2.2.1, hM1.2.1, hM1.1.2.2.2.2.1, hM1.2.2, hec, he1, heσ, hi, hii⟩,
    hιc, ?_, hf0, ⟨HG, hM1.1.2.1, h10.trans h, le_rfl, fun σ σ' hσ _ γ => ?_⟩, ?_⟩
  · ext w
    exact ⟨by rintro ⟨γ, rfl⟩; exact γ.1.2, fun hw => ⟨⟨⟨w, hw⟩, trivial⟩, rfl⟩⟩
  · obtain rfl : σ = ⟨σ', h (h10 σ'.2)⟩ := Subtype.ext hσ
    exact hcomp σ' γ
  rintro f z ⟨Ha, hao, -, hfc, hfm⟩ ⟨k, v, hv, hz⟩ hat
  have hat1 := top_at_change p hA hat (hz.symm ▸ CuspGroups₂.grp_self (v * y k * v⁻¹))
  obtain ⟨c4, -, hat4⟩ := hsec k ⟨v, hv⟩
  obtain ⟨Hb, hbo, -, hcm⟩ := top_at_comm p hat1 hat4
  obtain ⟨k', v', -, hk'⟩ := hCO.2 k ⟨v, hv⟩
  let w : (⊤ : Subgroup D) := ⟨v', trivial⟩ * x k' * (⟨v', trivial⟩ : (⊤ : Subgroup D))⁻¹
  have hw : ι w ∈ Cyc (v * y k * v⁻¹) := by
    have h2 : (w : D) ∈ Cyc ((⟨v, hv⟩ : D) * y k * (⟨v, hv⟩ : D)⁻¹) ⊓ ⊤ := by
      rw [hk']; exact CuspGroups₂.grp_self _
    have h3 : D.subtype (w : D) ∈ Cyc (D.subtype ((⟨v, hv⟩ : D) * y k * (⟨v, hv⟩ : D)⁻¹)) :=
      CuspGroups₂.grp_map_mem D.subtype continuous_subtype_val (Subgroup.mem_inf.1 h2).1
    rw [map_mul D.subtype, map_mul D.subtype, map_inv D.subtype] at h3
    exact h3
  obtain ⟨e', he', he1', Hc, hco, -, hcm'⟩ := top_at_change p hA hat1 hw
  obtain ⟨Hd, hdo, -, h0c, h0m⟩ := hf0
  obtain ⟨eG, heG, heG1, -⟩ := CuspGroups₂.exists_padicInt_hom_range_cyc p hM1.1.2.2.1 w
  let H5 := HG ⊓ (Ha ⊓ (Hb ⊓ (Hc ⊓ Hd)))
  have h5o : IsOpen (H5 : Set (padicInertiaSubgroup p)) :=
    hM1.1.2.1.inter (hao.inter (hbo.inter (hco.inter hdo)))
  let up : HG → H0 := fun σ' => ⟨σ', h (h10 σ'.2)⟩
  have hupc : Continuous up := continuous_subtype_val.subtype_mk _
  have hmem : ∀ σ' : HG, (σ' : padicInertiaSubgroup p) ∈ H5 → f (up σ') * (topExt p f1 c0 (up σ'))⁻¹ ∈ D := by
    intro σ' hσ
    have h2 : f (up σ') * (topExt p f1 c4 (up σ'))⁻¹ * (v * y k * v⁻¹) =
      (v * y k * v⁻¹) * (f (up σ') * (topExt p f1 c4 (up σ'))⁻¹) := hcm (up σ') hσ.2.2.1
    set τ := f (up σ') * (topExt p f1 c4 (up σ'))⁻¹ with hτ
    have h3 := descentField1 k (v⁻¹ * τ * v) (by
      have : v⁻¹ * τ * v * y k = v⁻¹ * (τ * (v * y k * v⁻¹)) * v := by group
      rw [this, h2]; group)
    have h4 : ((up σ' : H0) : padicInertiaSubgroup p) ∈ H1 := h10 σ'.2
    have h5 : f (up σ') * (topExt p f1 c0 (up σ'))⁻¹ =
        v * (v⁻¹ * τ * v) * v⁻¹ * (c4 ⟨_, h4⟩ * (c0 ⟨_, h4⟩ : F)⁻¹) := by
      rw [hτ]; simp only [topExt, dif_pos h4]; group
    rw [h5]
    exact D.mul_mem (D.mul_mem (D.mul_mem hv h3) (D.inv_mem hv))
      (D.mul_mem (c4 _).2 (D.inv_mem (c0 _).2))
  let c : HG → (⊤ : Subgroup D) := fun σ' =>
    if hσ : (σ' : padicInertiaSubgroup p) ∈ H5 then ⟨⟨_, hmem σ' hσ⟩, trivial⟩ else 1
  have hcv : ∀ σ' : HG, (σ' : padicInertiaSubgroup p) ∈ H5 → ι (c σ') = f (up σ') * (topExt p f1 c0 (up σ'))⁻¹ := by
    intro σ' hσ
    simp only [c, dif_pos hσ]
    rfl
  refine ⟨c, k', ⟨v', trivial⟩, ⟨H5, h5o, inf_le_left, ?_, fun σ τ hσ hτ => hιi ?_⟩,
    ⟨eG, heG, heG1, H5, h5o, inf_le_left, fun σ hσ => hιi ?_⟩,
    ⟨H5, h5o, inf_le_left.trans (h10.trans h), inf_le_left, fun σ σ' hσ hm => ?_⟩⟩
  · have hemb : Topology.IsInducing ι :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    rw [hemb.continuousOn_iff]
    refine ContinuousOn.congr (f := fun σ' => f (up σ') * (topExt p f1 c0 (up σ'))⁻¹) ?_
      fun σ' hσ => hcv σ' hσ
    exact (hfc.comp hupc.continuousOn fun σ' hσ => hσ.2.1).mul
      (h0c.comp hupc.continuousOn fun σ' hσ => hσ.2.2.2.2).inv
  · rw [map_mul, hcomp, hcv _ hσ, hcv _ hτ, hcv _ (H5.mul_mem hσ hτ)]
    have e1 : up (σ * τ) = up σ * up τ := rfl
    rw [e1, hfm _ _ hσ.2.1 hτ.2.1, h0m _ _ hσ.2.2.2.2 hτ.2.2.2.2, map_mul, map_inv]
    show _ = _ * (topExt p f1 c0 (up σ) * (ρ (up σ) _ * (ρ (up σ) _)⁻¹) * (topExt p f1 c0 (up σ))⁻¹)
    group
  · have h2 : f (up σ) * ρ (up σ) (ι w) * (f (up σ))⁻¹ = _ := hcm' (up σ) hσ.2.2.2.1
    have h3 := CuspGroups₂.padicInt_hom_ext_one p (ι.comp eG) e' (hιc.comp heG) he'
      (by rw [he1', MonoidHom.comp_apply, heG1]) (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
    rw [MonoidHom.comp_apply] at h3
    rw [h3, map_mul, map_mul, map_inv, hcomp, hcv _ hσ]
    refine Eq.trans ?_ h2
    show _ * (topExt p f1 c0 (up σ) * ρ (up σ) (ι w) * (topExt p f1 c0 (up σ))⁻¹) * _ = _
    group
  · obtain rfl : σ = up σ' := Subtype.ext hσ
    rw [hcv _ hm]; group

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
