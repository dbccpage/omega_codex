import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReductionHomomorphism
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.ActionOnReductions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B Topology

theorem reducedGroupSurjection_of_parts (h1 : LayerFixedOfResidueTrivial) (h2 : LayerResidueAutomorphismMatched) (h6 : LayerResiduesFinitelyGenerated)
    (h7 : TowerAutomorphismHasReduction) : ReducedGroupSurjection := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt Sb hCb hin
  classical
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  have huniq : ∀ (τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))
      (σ σ' : towerGaloisGroup₂ k₁ L A l (Set.range S)),
      (∀ (a : W) (h : σ a ∈ W), ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
        (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ a, h⟩) →
      (∀ (a : W) (h : σ' a ∈ W), ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
        (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ' a, h⟩) →
      σ = σ' := by
    intro τ σ σ' hs hs'
    have hv : ∀ a : W, W.valuation ((σ'⁻¹ * σ) a - a) < 1 := by
      intro a
      have e := (hs a ((hSt σ a).2 a.2)).symm.trans (hs' a ((hSt σ' a).2 a.2))
      rw [DecompositionActionOnReductions.red_eq] at e
      have := DecompositionActionOnReductions.lt_stab hSt σ'⁻¹ e
      rw [map_sub] at this
      convert this using 2
      rw [AlgEquiv.mul_apply]
      congr 1
      exact (AlgEquiv.symm_apply_apply σ' a).symm
    have h1' : σ'⁻¹ * σ = 1 := by
      apply AlgEquiv.ext
      intro x
      obtain ⟨N, hNl, hxN⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) x
      exact h1 hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt Sb hCb hin
        (σ'⁻¹ * σ) N hNl (fun a _ => hv a) x hxN
    exact (inv_mul_eq_one.1 h1').symm

  have hex : ∀ τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb),
      ∃ σ : towerGaloisGroup₂ k₁ L A l (Set.range S), ∀ (a : W) (h : σ a ∈ W),
        ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
          (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :
          AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ a, h⟩ := by
    intro τ
    have : CompactSpace (towerGaloisGroup₂ k₁ L A l (Set.range S)) := (compact_totallyDisconnected_towerGroup k₁ L A l (Set.range S)).1
    let C : FiniteGaloisIntermediateField L (twT k₁ L A l (Set.range S)) →
        Set (towerGaloisGroup₂ k₁ L A l (Set.range S)) := fun N =>
      {σ | ∀ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N.toIntermediateField → ∀ h : σ a ∈ W,
        ((τ ⟨_, hin a⟩ : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
          (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :
          AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ a, h⟩}
    have hne : ∀ N, (C N).Nonempty := by
      intro N
      obtain ⟨σ, hσ⟩ := h2 hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt Sb hCb
        hin τ N.toIntermediateField ⟨N.finiteDimensional, N.isGalois⟩
      exact ⟨σ, fun a ha h => hσ a ha h⟩
    have hcl : ∀ N, IsClosed (C N) := by
      intro N
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro σ hσ
      refine ⟨(σ * ·) '' (N.toIntermediateField.fixingSubgroup : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))),
        ?_, ?_, ⟨1, one_mem _, mul_one σ⟩⟩
      · rintro _ ⟨ρ', hρ', rfl⟩ hC
        apply hσ
        intro a haN h
        have e : (σ * ρ') a = σ a := by
          rw [AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ' a haN]
        have h' : (σ * ρ') a ∈ W := by rw [e]; exact h
        have := hC a haN h'
        rw [this]
        congr 1
        exact Subtype.ext e
      · exact (Homeomorph.mulLeft σ).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen _)
    have hdir : Directed (· ⊇ ·) C := by
      intro N₁ N₂
      refine ⟨N₁ ⊔ N₂, fun σ hσ a ha h => hσ a ((le_sup_left : N₁.toIntermediateField ≤
        N₁.toIntermediateField ⊔ N₂.toIntermediateField) ha) h,
        fun σ hσ a ha h => hσ a ((le_sup_right : N₂.toIntermediateField ≤
        N₁.toIntermediateField ⊔ N₂.toIntermediateField) ha) h⟩
    have : Nonempty (FiniteGaloisIntermediateField L (twT k₁ L A l (Set.range S))) := ⟨⊥⟩
    obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
      (fun N => (hcl N).isCompact) hcl
    refine ⟨σ, fun a h => ?_⟩
    obtain ⟨N, hNl, haN⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) (a : twT k₁ L A l (Set.range S))
    have : FiniteDimensional L N := hNl.1
    have : IsGalois L N := hNl.2
    exact Set.mem_iInter.1 hσ { toIntermediateField := N } a haN h
  choose ρf hρf using hex
  have hmul : ∀ τ₁ τ₂, ρf (τ₁ * τ₂) = ρf τ₁ * ρf τ₂ := by
    intro τ₁ τ₂
    refine huniq (τ₁ * τ₂) _ _ (hρf _) (fun a h => ?_)
    have ha2 := hρf τ₂ a ((hSt _ a).2 a.2)
    have e2 : τ₂ ⟨_, hin a⟩ = ⟨_, hin ⟨(ρf τ₂) a, (hSt _ a).2 a.2⟩⟩ := Subtype.ext ha2
    have ha1 := hρf τ₁ ⟨(ρf τ₂) a, (hSt _ a).2 a.2⟩ h
    show ((τ₁ (τ₂ ⟨_, hin a⟩) : twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb)) : AlgebraicClosure (IsLocalRing.ResidueField W)) = _
    rw [e2]
    exact ha1
  have hone : ρf 1 = 1 := huniq 1 _ _ (hρf 1) (fun a h => rfl)
  let ρ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) →* towerGaloisGroup₂ k₁ L A l (Set.range S) :=
    { toFun := ρf, map_one' := hone, map_mul' := hmul }
  refine ⟨ρ, ?_, ?_, fun τ a h => hρf τ a h⟩
  · refine continuous_of_continuousAt_one ρ ?_
    have : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
    have hGb : IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (twT (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
        (Set.range Sb)) := isGalois_proLTower _ _ _ l (Set.range Sb)
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨E, hEfd, hEn, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal L _ U).1 hU
    have hEsep : Algebra.IsSeparable L E := Algebra.isSeparable_tower_bot_of_isSeparable L E (twT k₁ L A l (Set.range S))
    have hEgal : IsGalois L E := isGalois_iff.2 ⟨hEsep, hEn⟩
    obtain ⟨s, hs⟩ := h6 hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt Sb hCb hin
      E ⟨hEfd, hEgal⟩
    have hsint : ∀ x ∈ (s : Set (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))), IsIntegral (IsLocalRing.ResidueField (towerRingComapBase W)) x :=
      fun x _ => Algebra.IsIntegral.isIntegral x
    have : FiniteDimensional (IsLocalRing.ResidueField (towerRingComapBase W))
        (IntermediateField.adjoin (IsLocalRing.ResidueField (towerRingComapBase W)) (s : Set (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)))) :=
      IntermediateField.finiteDimensional_adjoin hsint
    refine Filter.mem_map.2 (Filter.mem_of_superset ((IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.adjoin (IsLocalRing.ResidueField (towerRingComapBase W)) (s : Set (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))))).mem_nhds (one_mem _)) ?_)
    intro τ hτ
    apply hEU
    change ρf τ ∈ (E.fixingSubgroup : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hxE
    refine h1 hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt Sb hCb hin (ρf τ) E
      ⟨hEfd, hEgal⟩ (fun a haE => ?_) x hxE
    have hfix : τ ⟨_, hin a⟩ = ⟨_, hin a⟩ :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ (hs a haE)
    have e := hρf τ a ((hSt _ a).2 a.2)
    rw [hfix] at e
    have := (DecompositionActionOnReductions.red_eq W a ⟨(ρf τ) a, (hSt _ a).2 a.2⟩).1 e
    rw [Valuation.map_sub_swap] at this
    exact this
  · intro σ
    obtain ⟨τ, hτ⟩ := h7 hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt Sb hCb hin σ
    exact ⟨τ, huniq τ _ _ (hρf τ) hτ⟩

end G
end PadicSections
