import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.ExtensionByZero

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def restrictedEigenHoms {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {D : Subgroup F} (ρ2 : H2 →* MulAut D) (U' : Subgroup D)
    (HU : Subgroup (padicInertiaSubgroup p)) : Set (U' → ℂ_[p]) :=
  {ψ | ∃ k : ℤ, isCyclotomicEigenHom p ρ2 U' HU k ψ ∧ (ψ ≠ 0 → ∃ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p))
    (Ψ : V → ℂ_[p]), IsOpen (V : Set F) ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ Ψ ≠ 0 ∧
      isCyclotomicEigenHom p ρ V H k Ψ)}

theorem restrict_mem_restrictedEigenHoms {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {D : Subgroup F} {h2 : H2 ≤ H0} {f2 : H2 → F}
    {ρ2 : H2 →* MulAut D} (hT : TwistOn p ρ D H2 h2 f2 ρ2) (U' : Subgroup D) (U : Subgroup F)
    (hUo : IsOpen (U : Set F)) (HG HU : Subgroup (padicInertiaSubgroup p)) (hHGo : IsOpen (HG : Set (padicInertiaSubgroup p)))
    (hHG0 : HG ≤ H0) (hKG : actionPreservesSubgroup p ρ HG U)
    (hHU : ∀ σ : H2, (σ : padicInertiaSubgroup p) ∈ HU → f2 σ ∈ U ∧ (σ : padicInertiaSubgroup p) ∈ HG)
    (hUU : ∀ u : U', ((u : D) : F) ∈ U) (k : ℤ) (Ψ : U → ℂ_[p]) (hΨ : isCyclotomicEigenHom p ρ U HG k Ψ) :
    (fun u : U' => Ψ ⟨u, hUU u⟩) ∈ restrictedEigenHoms p ρ ρ2 U' HU := by
  refine ⟨k, ⟨⟨hΨ.1.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
    fun u v => (congrArg Ψ (Subtype.ext rfl : (⟨(((u * v : U') : D) : F), hUU _⟩ : U) =
      ⟨u, hUU u⟩ * ⟨v, hUU v⟩)).trans (hΨ.1.2 _ _)⟩, fun σ hσ u hh => ?_⟩,
    fun hne => ⟨U, HG, Ψ, hUo, hHGo, hHG0, fun h0 => hne (funext fun u => by rw [h0]; rfl), hΨ⟩⟩
  obtain ⟨hfU, hσG⟩ := hHU σ hσ
  have hρu : ρ ⟨σ, h2 σ.2⟩ ((u : D) : F) ∈ U := (hKG ⟨σ, h2 σ.2⟩ hσG _).2 (hUU u)
  have e1 : (⟨(((⟨ρ2 σ u, hh⟩ : U') : D) : F), hUU _⟩ : U) =
      ⟨f2 σ, hfU⟩ * ⟨ρ ⟨σ, h2 σ.2⟩ ((u : D) : F), hρu⟩ * ⟨f2 σ, hfU⟩⁻¹ :=
    Subtype.ext (by simp [hT.2.2])
  show Ψ _ = _
  rw [e1, AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_hom_conj hΨ.1.2]
  exact hΨ.2 ⟨σ, h2 σ.2⟩ hσG ⟨_, hUU u⟩ hρu

theorem exists_hom_mem_span_restrictedEigenHoms {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hP : ProP p F) (hSu : Surf p (⊤ : Subgroup F)) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ)
    (hLU : AbsoluteGrothendieck.ClosedSurfaceGroups.HomExtendsToOpenSubgroup p) {D : Subgroup F} (hD : IsClosed (D : Set F))
    (hFD : IsFreeProP p (⊤ : Subgroup D)) {h2 : H2 ≤ H0} {f2 : H2 → F} {ρ2 : H2 →* MulAut D}
    (hT : TwistOn p ρ D H2 h2 f2 ρ2) (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (hA2 : isJointlyContinuousAction p H2 D ρ2)
    (U' : Subgroup D) (hU' : IsOpen (U' : Set D)) :
    ∃ HU : Subgroup (padicInertiaSubgroup p), IsOpen (HU : Set (padicInertiaSubgroup p)) ∧ HU ≤ H2 ∧ actionPreservesSubgroup p ρ2 HU U' ∧
      ∀ φ : U' → ℂ_[p], isContinuousHomToCp p U' φ → φ ∈ Submodule.span ℂ_[p] (restrictedEigenHoms p ρ ρ2 U' HU) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hPD : ProP p D := prop_sub p hP D
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p D hPD hFD U' hU'
  have hU'c : IsClosed (U' : Set D) := U'.isClosed_of_isOpen hU'
  have hGc : IsClosed ((U'.map D.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact (hU'c.isCompact.image continuous_subtype_val).isClosed
  have hfd := finiteDimensional_characters_map_subtype p hU'c ha
  obtain ⟨U, hUo, hGU, -, hext⟩ := hLU F hP hSu (U'.map D.subtype) ⊤ hGc (by simp) le_top hfd
  obtain ⟨HG, hHGo, hHG0, hKG, hdec⟩ := hG1 U hUo
  obtain ⟨HK, hHKo, hHK2, hKK⟩ := keeps_open p ρ2 hH2 hA2 U' hU'
  obtain ⟨Hf, hHfo, hHf2, hHf⟩ := exists_open_cocycle_mem_subgroup p hT hH2 U hUo
  have hUU : ∀ u : U', ((u : D) : F) ∈ U := fun u => hGU ⟨u, u.2, rfl⟩
  refine ⟨HK ⊓ Hf ⊓ HG, by
      rw [Subgroup.coe_inf, Subgroup.coe_inf]
      exact (hHKo.inter hHfo).inter hHGo,
    (inf_le_left.trans inf_le_left).trans hHK2, fun σ hσ => hKK σ hσ.1.1, fun φ hφ => ?_⟩
  have hmem : ∀ σ : H2, (σ : padicInertiaSubgroup p) ∈ HK ⊓ Hf ⊓ HG → f2 σ ∈ U ∧ (σ : padicInertiaSubgroup p) ∈ HG :=
    fun σ hσ => ⟨hHf σ hσ.1.2, hσ.2⟩
  choose l hl hlv using fun j : Fin h => AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha)
    (fun i => if i = j then (1 : ℤ_[p]) else 0)
  rw [hom_eq_sum_smul_dual_of_free p U' hU' ha l hl hlv φ hφ]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨L, hL, hLl⟩ := hext (subgroupExtendByZero p D (l j)) (isHom_subgroupExtendByZero p (l j) (hl j))
  obtain ⟨n, c, Ψ, k, hΨ, hdecL⟩ := hdec _ (isHom_padicIntToPadicComplex_comp p U L hL)
  have heq : (fun u : U' => padicIntToPadicComplex₅ p (l j u)) = ∑ i, c i • fun u : U' => Ψ i ⟨u, hUU u⟩ := by
    funext u
    have h1 := congrFun hdecL ⟨u, hUU u⟩
    simp only at h1
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hm : ((u : D) : F) ∈ U'.map D.subtype := ⟨u, u.2, rfl⟩
    rw [← h1, hLl _ hm, extendByZero_apply_coe]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (restrict_mem_restrictedEigenHoms p ρ hT U' U hUo HG _ hHGo hHG0 hKG hmem hUU (k i) (Ψ i) (hΨ i)))

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
