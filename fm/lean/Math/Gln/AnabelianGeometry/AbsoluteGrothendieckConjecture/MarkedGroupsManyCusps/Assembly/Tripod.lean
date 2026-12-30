import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem atCusp_res {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (z : F)
    (hz : AtCusp p ρ z) (V : Subgroup F) (y : V) (hy : Cyc (y : F) = Cyc z ⊓ V) (h : H1 ≤ H0)
    (ρ1 : H1 →* MulAut V) (hρ : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) :
    ∃ e : Multiplicative ℤ_[p] →* V, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      ∀ σ : H1, ρ1 σ y = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  obtain ⟨e, he, he1, heσ⟩ := hz
  have hyz : (y : F) ∈ Cyc z ⊓ V := hy ▸ CuspGroups₂.grp_self (y : F)
  have hyz1 : (y : F) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by rw [he1]; exact hyz.1
  obtain ⟨a, ha⟩ := (CuspDistribution.kap_range p e he (y : F)).1 hyz1
  let f : Multiplicative ℤ_[p] →* F := e.comp (CuspGroups₂.padicMulHom p a)
  have hf : Continuous f := he.comp (CuspGroups₂.padicMulHom_cont p a)
  have hf1 : f (Multiplicative.ofAdd 1) = y := by
    show e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd 1)) = y
    rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_one, ha]
  have hfV : ∀ u, f u ∈ V := by
    intro u
    have h1 := CuspGroups₂.padicInt_hom_mem_cyc p f hf u
    rw [hf1, hy] at h1
    exact h1.2
  refine ⟨f.codRestrict V hfV, hf.subtype_mk _, Subtype.ext hf1, fun σ => Subtype.ext ?_⟩
  rw [hρ]
  have hc : Continuous (ρ ⟨σ, h σ.2⟩) := hA.comp (continuous_const.prodMk continuous_id)
  have key := CuspGroups₂.grp_loc_ext p (ρ ⟨σ, h σ.2⟩) hc e he (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) 1
    (by rw [he1, heσ]; simp) a
  rw [ha] at key
  rw [key]
  show _ = e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
  rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_comm a]
  simp

theorem conditionDOfWCuspidal_of_propositionAllCuspNumbers (hSch : OpenSubgroupTypeWithCusps p) (hRes : RestrictionStatement p) (hLink : LinkStatement p) (hPn : PropositionAllCuspNumbers p) :
    ConditionDOfWCuspidal p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ hW c hc V hV
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨g', m, α', β', y, hMS, hCO, hlast⟩ := hSch F g n α β x hM.1.2.2.1 hM.2.1 V hV c
  obtain ⟨H1, h10, ρ1, hρ1, hM1, hZ1, hW1⟩ :=
    hRes H0 F ρ g n α β x hM V g' (m + 1) α' β' y hV hMS hCO
  obtain ⟨hi, hii⟩ := hLink H1 V ρ1 g' (m + 1) α' β' y hM1 (hZ1 hZ) (hW1 hW)
  obtain ⟨e, hec, he1, heσ⟩ :=
    atCusp_res p ρ hM.1.2.2.2.2.1 (x c) hc V (y (Fin.last m)) hlast h10 ρ1 hρ1
  have hP : MarkedGroupHypotheses p H1 V ρ1 α' β' y e :=
    ⟨hM1.1.1, hM1.1.2.1, hM1.1.2.2.1, hM1.2.1, hM1.1.2.2.2.2.1, hM1.2.2, hec, he1, heσ, hi, hii⟩
  obtain ⟨H, hHo, hH1, hf⟩ := hPn H1 V ρ1 g' m α' β' y e hP
  have hin : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, u ∈ V → ρ σ u ∈ V := by
    intro σ hσ u hu
    have h2 : ((ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩ : V) : F) = ρ σ u := hρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩
    rw [← h2]
    exact (ρ1 ⟨σ, hH1 hσ⟩ ⟨u, hu⟩).2
  refine ⟨H, hHo, hH1.trans h10, fun σ hσ u => ⟨fun hu => ?_, hin σ hσ u⟩, fun f hfp => ?_⟩
  · have h3 := hin σ⁻¹ (by simpa using H.inv_mem hσ) _ hu
    simpa using h3
  · obtain ⟨k, cc, ψ, kk, hψ, hsum⟩ := hf f hfp
    refine ⟨k, cc, ψ, kk, fun i => ⟨(hψ i).1, fun σ hσ v hv => ?_⟩, hsum⟩
    have h4 := (hψ i).2 ⟨σ, hH1 hσ⟩ hσ v
    have h5 : ρ1 ⟨σ, hH1 hσ⟩ v = ⟨ρ σ (v : F), hv⟩ := Subtype.ext (hρ1 _ _)
    rw [h5] at h4
    exact h4

theorem conditionDUnderNoStableClass_of_conditionDOfWCuspidal (hDZ : ConditionDOfWCuspidal p) : ConditionDUnderNoStableClass p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hNS hgW c hc
  have hZ := cuspSupportOfNoStableClass_holds p H0 F ρ g n α β x hM hNS
  have hW : OnlyWeightsZeroOne p ρ := hgW.elim
    (fun hg => genusZeroWeightsOfCuspSupport_of_localVanishing p (vanishingOfLocalVanishing_holds₂ p) (CuspDistribution.kap_main p) (CharacterAverageTrace.momentEqIndexMulDistribution_holds p) H0 F ρ g n α β x hM hZ hg)
    id
  exact hDZ H0 F ρ g n α β x hM hZ hW c hc

theorem conditionDForTripod_of_conditionDOfWCuspidal (hDZ : ConditionDOfWCuspidal p) : ConditionDForTripod p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp h hc
  have hM := RankFormulas.mHyp_tripod p x y ρ hp h
  exact hDZ H0 F ρ 0 3 _ _ _ hM (cuspSupportTripod_holds p H0 F ρ 0 3 _ _ _ hM rfl rfl)
    (tripodWeightsZeroOne_holds p H0 F x y ρ hp h) 0 hc

end AbsoluteGrothendieck.MagnusFoxCusps.Top
