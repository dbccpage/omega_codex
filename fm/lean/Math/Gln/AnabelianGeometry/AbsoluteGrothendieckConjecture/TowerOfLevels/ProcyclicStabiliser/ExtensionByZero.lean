import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightDecompositionBounds.Saturation

namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂ AbsoluteGrothendieck.DeterminantFactorization
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
  {H1 : Subgroup (padicInertiaSubgroup p)} {h10 : H1 ≤ H0} (ρ1 : H1 →* MulAut V)
  (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))

open Classical in
def subgroupExtendByZero₂ (V : Subgroup F) (l : V → ℤ_[p]) (x : F) : ℤ_[p] := if h : x ∈ V then l ⟨x, h⟩ else 0
theorem subgroupExtendByZero_of_mem (l : V → ℤ_[p]) {x : F} (h : x ∈ V) : subgroupExtendByZero₂ V l x = l ⟨x, h⟩ := dif_pos h

include hρ1 in
theorem mem_weight_map_subtype {U : Subgroup V} {k : ℤ} {φ : U → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p ρ1 U k) :
    (fun w => φ (ofMapSubtype U w)) ∈ HomsOfWeight₂ p ρ (U.map V.subtype) k := by
  obtain ⟨H, h1, h2, h3⟩ := h
  exact ⟨H, h1, h2.trans h10, eig_dn p ρ1 hρ1 h2 h3⟩

include hρ1 hH1 in
theorem abH_restrict_subgroup {U : Subgroup V} {W : Subgroup F} (hW : U.map V.subtype = W) {l : F → ℤ_[p]} (h : AbH p ρ W l) :
    AbH p ρ1 U fun v => l v := by
  subst hW
  refine ⟨⟨h.1.1.comp continuous_subtype_val.continuousOn fun v hv => ⟨v, hv, rfl⟩,
    fun a ha b hb => h.1.2 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩⟩, fun v hv => h.2 (toMapSubtype U v) ?_⟩
  rintro ψ ⟨H, h1, -, h3⟩
  exact hv _ ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact h1.inter hH1, inf_le_right,
    eig_up p ρ1 hρ1 inf_le_left h3⟩

include hρ1 in
theorem abH_subgroupExtendByZero {U : Subgroup V} {W : Subgroup F} (hW : U.map V.subtype = W) {l : V → ℤ_[p]} (h : AbH p ρ1 U l) :
    AbH p ρ W (subgroupExtendByZero₂ V l) := by
  subst hW
  refine ⟨⟨?_, ?_⟩, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun w : U.map V.subtype => ofMapSubtype U w :=
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
    exact (h.1.1.domRestrict.comp hc).congr fun w => (subgroupExtendByZero_of_mem l (coe_mem_of_map_subtype U w)).symm
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have := h.1.2 a ha b hb
    rw [subgroupExtendByZero_of_mem l (x := V.subtype a) a.2, subgroupExtendByZero_of_mem l (x := V.subtype b) b.2, 
      subgroupExtendByZero_of_mem l (x := V.subtype a * V.subtype b) (V.mul_mem a.2 b.2)]
    exact this
  · rw [subgroupExtendByZero_of_mem l (coe_mem_of_map_subtype U w)]
    exact h.2 (ofMapSubtype U w) fun φ hφ => hw _ (mem_weight_map_subtype ρ1 hρ1 hφ)

def homTransportToImage₂ (U : Subgroup V) : ContinuousPadicComplexHoms p U →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p (U.map V.subtype) where
  toFun φ := ⟨fun w => (φ : U → ℂ_[p]) (ofMapSubtype U w), isHom_comp_ofMapSubtype p U φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extension_by_zero_relation [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hii : WeightOneFixedVector p)
    (hG : GalHyp p H0 F ρ) (hW : OnlyWeightsZeroOne p ρ) (hV : IsOpen (V : Set F)) : ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ v ∈ V ∧ ∀ l, AbH p ρ V l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S → S ≤ V →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), AbH p ρ V l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ ((k : ℝ) + c) * C / (V'.relIndex S : ℝ) := by
  obtain ⟨H1, hH1, h10, hK, -⟩ := hG.2.2.2.2.2 V hV
  have hρ1 : ∀ (σ : H1) (v : V), ((restrictedActionHom p V ρ H1 h10 hK σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v := fun _ _ => rfl
  generalize restrictedActionHom p V ρ H1 h10 hK = ρ1 at hρ1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p F hG.2.2.1 hG.2.2.2.1 V hV
  obtain ⟨c, hc⟩ := hii H1 V ρ1 ⟨hG.1, hH1, proP_subgroup_of_isOpen p hG.2.2.1 hV, ⟨h, _, Hi.hi_top ha⟩,
    isAction_restrict_subgroup p _ hρ1 hG.2.2.2.2.1, restriction_g1 p _ hρ1 hV hH1 hG.2.2.2.2.2⟩ (weightsZeroOne_restrict_open p _ hρ1 hV hW)
  have ht : (⊤ : Subgroup V).map V.subtype = V := by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine ⟨c, fun k V' S hV' h1 h2 Ω _ _ _ Y y0 yS C yC l φ hl hφ => ?_⟩
  obtain ⟨U, rfl⟩ : ∃ U : Subgroup V, U.map V.subtype = V' := ⟨_, Subgroup.map_subgroupOf_eq_of_le (h1.trans h2)⟩
  obtain ⟨S1, rfl⟩ : ∃ U : Subgroup V, U.map V.subtype = S := ⟨_, Subgroup.map_subgroupOf_eq_of_le h2⟩
  rw [Subgroup.relIndex_map_map_of_injective _ _ V.subtype_injective]
  have hm : ∀ v : V, (v : F) ∈ U.map V.subtype ↔ v ∈ U := fun v => Subgroup.mem_map_iff_mem V.subtype_injective
  have := hc k U S1 (fun v => ?_) ((Subgroup.map_le_map_iff_of_injective V.subtype_injective).1 h1) Ω
    (Y ∘ₗ homTransportToImage₂ U) (fun ψ hψ => y0 _ (mem_weight_map_subtype ρ1 hρ1 hψ)) (fun s hs ψ ψ' hψ => yS s ⟨s, hs, rfl⟩ _ _ fun u u' e =>
      hψ (ofMapSubtype U u) (ofMapSubtype U u') (Subtype.ext e)) C (fun l1 ψ hl1 hψ => yC _ _ (abH_subgroupExtendByZero ρ1 hρ1 rfl hl1) fun u =>
      (hψ (ofMapSubtype U u)).trans (congrArg _ (subgroupExtendByZero_of_mem l1 (coe_mem_of_map_subtype U u)).symm)) (fun v => l v)
    ⟨fun u => φ.1 (toMapSubtype U u), isHom_comp_toMapSubtype p U φ.2⟩ (abH_restrict_subgroup ρ1 hρ1 hH1 ht hl) fun u => hφ (toMapSubtype U u)
  · exact this
  · rw [← hm, hV']
    refine ⟨fun h l1 hl1 => ?_, fun h => ⟨v.2, fun l1 hl1 => h _ (abH_restrict_subgroup ρ1 hρ1 hH1 ht hl1)⟩⟩
    have := h.2 _ (abH_subgroupExtendByZero ρ1 hρ1 ht hl1)
    rwa [subgroupExtendByZero_of_mem l1 v.2] at this

end
end AbsoluteGrothendieck.LevelTower.Ee
