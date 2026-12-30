import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]
section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem top_at_change (hA : isJointlyContinuousAction p H0 F ρ) {f : H0 → F} {z z' : F} (h : TwistActsByCharacterPower p ρ f z)
    (hz : z' ∈ Cyc z) : TwistActsByCharacterPower p ρ f z' := by
  obtain ⟨e, he, he1, H1, ho, hle, hm⟩ := h
  obtain ⟨a, ha⟩ := (CuspDistribution.kap_range p e he z').1 (by rw [he1]; exact hz)
  refine ⟨e.comp (CuspGroups₂.padicMulHom p a), he.comp (CuspGroups₂.padicMulHom_cont p a), ?_, H1, ho, hle, fun σ hσ => ?_⟩
  · show e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd 1)) = z'
    rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_one, ha]
  · have hc : Continuous (ρ σ) := hA.comp (continuous_const.prodMk continuous_id)
    have h2 : f σ * ρ σ z * (f σ)⁻¹ = _ := hm σ hσ
    have key := CuspGroups₂.grp_loc_ext p (ρ σ) hc e he (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) (f σ)⁻¹
      (by rw [he1, ← h2]; group) a
    rw [ha] at key
    show _ = e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    rw [key, CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_comm a]
    group

theorem top_at_comm {f f' : H0 → F} {z : F} (h : TwistActsByCharacterPower p ρ f z) (h' : TwistActsByCharacterPower p ρ f' z) :
    Near p H0 fun σ => f σ * (f' σ)⁻¹ * z = z * (f σ * (f' σ)⁻¹) := by
  obtain ⟨e, he, he1, H1, ho, hle, hm⟩ := h
  obtain ⟨e', he', he1', H2, ho', -, hm'⟩ := h'
  refine ⟨H1 ⊓ H2, ho.inter ho', inf_le_left.trans hle, fun σ hσ => ?_⟩
  have h1 : f σ * ρ σ z * (f σ)⁻¹ = _ := hm σ hσ.1
  have h2 : f' σ * ρ σ z * (f' σ)⁻¹ = _ := hm' σ hσ.2
  rw [CuspGroups₂.padicInt_hom_ext_one p e' e he' he (by rw [he1, he1'])] at h2
  set τ := f σ * (f' σ)⁻¹ with hτ
  set w := e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) with hw
  have h3 : w * τ = τ * w := by
    have : τ * w = f σ * ρ σ z * (f σ)⁻¹ * τ := by rw [← h2, hτ]; group
    rw [this, h1]
  have descentField1 : Cyc w ≤ Subgroup.centralizer {τ} :=
    Subgroup.topologicalClosure_minimal _
      (by rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]; exact h3)
      (by
        have : ((Subgroup.centralizer {τ} : Subgroup F) : Set F) = {w | w * τ = τ * w} := by
          ext w; exact Subgroup.mem_centralizer_singleton_iff
        rw [this]
        exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
  have h4 := CuspGroups₂.padicInt_hom_mem_cyc p (e.comp (CuspGroups₂.padicMulHom p (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    (he.comp (CuspGroups₂.padicMulHom_cont p _)) (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((σ⁻¹ : H0) : padicInertiaSubgroup p)))
  simp only [MonoidHom.comp_apply, CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_one] at h4
  rw [show inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p ((σ⁻¹ : H0) : padicInertiaSubgroup p) = 1 by simp [inertiaCyclotomicCharVal], he1] at h4
  exact (Subgroup.mem_centralizer_singleton_iff.1 (descentField1 h4)).symm

open Classical in
def topExt {D : Subgroup F} {H1 : Subgroup (padicInertiaSubgroup p)} (f : H1 → F) (c : H1 → D) : H0 → F :=
  fun σ => if h : (σ : padicInertiaSubgroup p) ∈ H1 then (c ⟨σ, h⟩ : F) * f ⟨σ, h⟩ else 1

theorem cocycle_topExt_of_twistOn {D : Subgroup F} {H1 : Subgroup (padicInertiaSubgroup p)} (ho : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    {h : H1 ≤ H0} {f : H1 → F} {ρ1 : H1 →* MulAut D} (ht : TwistOn p ρ D H1 h f ρ1) {c : H1 → D}
    (hc : Continuous c) (hm : ∀ σ τ, c (σ * τ) = c σ * ρ1 σ (c τ)) : Coc p ρ (topExt p f c) := by
  refine ⟨H1, ho, h, ?_, fun σ τ hσ hτ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hi : Continuous fun σ : {σ : H0 | (σ : padicInertiaSubgroup p) ∈ H1} => (⟨σ.1.1, σ.2⟩ : H1) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine ((continuous_subtype_val.comp (hc.comp hi)).mul (ht.1.comp hi)).congr fun σ => ?_
    have h2 : ((σ : H0) : padicInertiaSubgroup p) ∈ H1 := σ.2
    simp only [Set.domRestrict_apply, topExt, dif_pos h2]
    rfl
  · have h3 : ((σ * τ : H0) : padicInertiaSubgroup p) ∈ H1 := H1.mul_mem hσ hτ
    simp only [topExt, dif_pos hσ, dif_pos hτ, dif_pos h3]
    have e1 : (⟨(σ * τ : H0), h3⟩ : H1) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
    rw [e1, hm, ht.2.1, Subgroup.coe_mul, ht.2.2, map_mul]
    group

theorem top_ext_tw {D : Subgroup F} {H1 : Subgroup (padicInertiaSubgroup p)}
    {h : H1 ≤ H0} {f : H1 → F} {ρ1 ρ' : H1 →* MulAut D} (ht : TwistOn p ρ D H1 h f ρ1) {c : H1 → D}
    (hw : ∀ σ z, ρ' σ z = c σ * ρ1 σ z * (c σ)⁻¹) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H1) (d : D) :
    ((ρ' ⟨σ, hσ⟩ d : D) : F) = topExt p f c σ * ρ σ d * (topExt p f c σ)⁻¹ := by
  simp only [topExt, dif_pos hσ]
  rw [hw, Subgroup.coe_mul, Subgroup.coe_mul, ht.2.2, Subgroup.coe_inv]
  group
end

theorem vertexGroupPresentation_of_section_twist (hS : SectionAtConjugateCusp p) (hI : HypothesesPassToTwist p) : VertexGroupPresentation p := by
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
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictionToOpenSubgroup_holds₃ p H1 D ρ0 g n α β y hM0 ⊤ g' (m + 1) α' β' x hT hMS hCO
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
