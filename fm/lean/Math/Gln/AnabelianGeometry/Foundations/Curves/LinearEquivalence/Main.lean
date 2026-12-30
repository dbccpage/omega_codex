import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerDivisors

noncomputable section

namespace PadicSections
namespace G

open B

theorem LBlockL6 (hL2 : ReducedPrincipalDivisorsGenerate) (hL3 : OrdinarityCriterion) (hL5 : ExistsNormalFormAvoiding) (hL6 : NonprincipalTranslateSeparates) (hdiv : NonzeroFunctionHasDivisor)
    (hdeg0 : PrincipalDivisorDegreeZeroAlgClosed) (hdm : PlaceBijectionPreservesDegree) (hmap : NormalFormPullback) (hred : PlaceBijectionPreservesReduced)
    (hadd : NormalFormAddReduced) (hm1 : NormalFormFirstRoundedSum) (hnp : NormalFormCoprimeCoefficient) (hflip : SwapSidesOfInputs)
    (hfld : TowerIsFunctionFieldOverConstants) (hprin : PrincipalDivisorOnPlacesOverConstants) (hsurj : PlaceOverConstantsRestrictionSurjective) (hop : PartnerSubgroupIsOpen) (hbeta : InducedPlaceBijectionOverConstants)
    (hbin : LinearEquivalenceInputsOverConstants) : VariantCharTwoFourthStep := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hA hB H hHo D D' hDD'
  have hH0 := hH
  obtain ⟨hl, hc1, -, -, hF₁, hF₂, -⟩ := hH0
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact hc1 (CharP.cast_eq_zero ka₁ 2)
  have hHo' := hop l ka₁ ka₂ K₁ K₂ al H hHo
  obtain ⟨hac2, hff2⟩ := hfld l ka₂ K₂ hl hF₂ H hHo
  obtain ⟨hac1, hff1⟩ := hfld l ka₁ K₁ hl hF₁ (partner al H) hHo'
  obtain ⟨β, hβ⟩ := hbeta l ka₁ ka₂ K₁ K₂ al z z' be hH hA H hHo
  obtain ⟨S, BB, BB', hBB, hBB', hin⟩ := hbin l ka₁ ka₂ K₁ K₂ al z z' be hH hK hA hB H hHo β hβ
  have hrel : DivisorOnPlacesOverConstants (FixedFieldInfDelta (partner al H)) D' = Finsupp.domCongr β (DivisorOnPlacesOverConstants (FixedFieldInfDelta H) D) := by
    ext P'
    obtain ⟨P, rfl⟩ := β.surjective P'
    obtain ⟨V, hV⟩ := hsurj l ka₂ K₂ hl hF₂ H hHo P
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    show D' (β P).1 = D P.1
    rw [hβ V P hV, hV, hDD' V]
  have htop : D ⊤ = D' ⊤ := by
    have e := hDD' ⊤
    rw [hA.1, restrictValuationSubring_top, restrictValuationSubring_top] at e
    exact e
  have einv : ∀ X : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H), Finsupp.domCongr β.symm (Finsupp.domCongr β X) = X := by
    intro X
    rw [← Finsupp.domCongr_symm]; exact (Finsupp.domCongr β).symm_apply_apply X
  rw [hprin l ka₂ K₂ hl hF₂ H hHo D, hprin l ka₁ K₁ hl hF₁ (partner al H) hHo' D', hrel, ← htop]
  constructor
  · rintro ⟨h0, hp⟩
    exact ⟨h0, domCongr_mem_prin_of_mem_prin hL2 hL3 hL5 hL6 hdiv hdeg0 hdm hmap hred hadd hm1 hnp l hl hl2 _ _ _ _
      hff2 hff1 β S BB BB' hBB hBB' hin _ hp⟩
  · rintro ⟨h0, hp⟩
    refine ⟨h0, ?_⟩
    have h := domCongr_mem_prin_of_mem_prin hL2 hL3 hL5 hL6 hdiv hdeg0 hdm hmap hred hadd hm1 hnp l hl hl2 _ _ _ _
      hff1 hff2 β.symm _ BB' BB hBB' hBB (hflip l _ _ _ _ β S BB BB' hin) _ hp
    rw [einv] at h
    exact h

end G
end PadicSections

end
