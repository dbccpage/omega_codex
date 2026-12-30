import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.WeightZero

namespace AbsoluteGrothendieck.WeightTowerSplitting.Sub
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.SenWeightsSurfaceGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Subgroup F} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {H1 : Subgroup (padicInertiaSubgroup p)} {h10 : H1 ≤ H0}
  {ρ1 : H1 →* MulAut V} (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
include hρ1

theorem uniform_weights_restrict_index_mul_atEveryPrime (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ) {s : ℤ → ℕ} (hU : Unif p ρ s) (hV : IsOpen (V : Set F))
    (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) : Unif p ρ1 (fun k => V.index * s k) := by
  classical
  intro V' M hV' hM hMn hMV ψ hψ Th hTh k
  have hBo := isOpen_map_subtype_of_isOpen₂ hV M hM
  have hAo := isOpen_map_subtype_of_isOpen₂ hV V' hV'
  have : Finite (F ⧸ M.map V.subtype) := (M.map V.subtype).quotient_finite_of_isOpen hBo
  have : (M.map V.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := (M.map V.subtype).normalCore with hN
  have hNo : IsOpen (N : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((M.map V.subtype).normalCore_isClosed ((M.map V.subtype).isClosed_of_isOpen hBo))
  have hNn : N.Normal := Subgroup.normalCore_normal _
  have hNB : N ≤ M.map V.subtype := (M.map V.subtype).normalCore_le
  have hNA : N ≤ V'.map V.subtype := hNB.trans (Subgroup.map_mono hMV)
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNi : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨ThN, hThN⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen_atEveryPrime p hG N hNo
  have hUF := hU (V'.map V.subtype) N hAo hNo hNn hNA (characterOnImage p V' ψ)
    (fun m hm => characterOnImage_eq_one_of_mem_map p M V' ψ hψ m (hNB hm)) ThN hThN k
  have hinj := homRestrictToNormal_injective p M N hNB hNi
  have hRT := homRestrictToNormal_senOperator p M N hNB hρ1 hV hH1 hG.2.2.2.2.2 hM hNo hTh hThN
  have hmap : (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V' ψ).map (homRestrictToNormal p M N hNB) =
      Module.End.eigenspace ThN (k : ℂ_[p]) ⊓ Iso p N (V'.map V.subtype) (characterOnImage p V' ψ) := by
    apply le_antisymm
    · rintro _ ⟨φ, hφ0, rfl⟩
      have hφ := Submodule.mem_inf.1 hφ0
      refine Submodule.mem_inf.2 ⟨?_, homRestrictToNormal_mem_isotypic p M N hNB V' hMV ψ φ hφ.2⟩
      have h1 := hφ.1
      rw [Module.End.mem_eigenspace_iff] at h1 ⊢
      rw [← hRT, h1, map_smul]
    · intro φN hφN
      replace hφN := Submodule.mem_inf.1 hφN
      obtain ⟨φ, hR, hφI⟩ := exists_isotypic_homRestrictToNormal_eq p M V' hMn hMV ψ hψ N hNn hNo hNB φN hφN.2
      refine ⟨φ, ?_, hR⟩
      refine Submodule.mem_inf.2 ⟨?_, hφI⟩
      have h1 := hφN.1
      rw [Module.End.mem_eigenspace_iff] at h1 ⊢
      apply hinj
      rw [hRT, hR, h1, map_smul, hR]
  have hfin := (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (homRestrictToNormal p M N hNB) hinj
    (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V' ψ))).trans (by rw [hmap])
  rw [hfin, hUF, Subgroup.index_map_subtype]
  beta_reduce
  by_cases h : ψ = 1
  · rw [if_pos h, if_pos ((characterOnImage_eq_one_iff p V' ψ).2 h)]
    ring
  · rw [if_neg h, if_neg (mt (characterOnImage_eq_one_iff p V' ψ).1 h)]
    ring

end

end AbsoluteGrothendieck.WeightTowerSplitting.Sub
