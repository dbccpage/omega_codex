import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.OddCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerDivisors

noncomputable section

namespace PadicSections
namespace G

open B

def ConstantExtensionIsFunctionField₃ : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    l.Prime → (l : ka) ≠ 0 → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      IsAlgClosed (towerFieldConstants (FixedFieldInfDelta H)) ∧ IsFunField (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ∧
        (l : towerFieldConstants (FixedFieldInfDelta H)) ≠ 0

def PrincipalDivisorsOnPlaces : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ D : ValuationDivisor₂ (FixedFieldInfDelta H), IsPrincipalValuationDivisor₂ D ↔ D ⊤ = 0 ∧ DivisorOnPlacesOverConstants (FixedFieldInfDelta H) D ∈ Prin (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)

def PlaceRestrictionSurjective₂ : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    l.Prime → IsFunField ka K → ∀ H : Subgroup (Gal ka K l), IsOpenSub H →
      ∀ P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H), ∃ V : ValuationSubring (M ka K l),
        P.1 = restrictValuationSubring (FixedFieldInfDelta H) V

def InducedPlaceBijection₂ : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∃ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        ∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)

def PartnerKummerCoversBothWays : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂]
    [Finite ka₂] [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be), p.Prime → p ≠ 2 →
    ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      ∀ β : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H) ≃
          HPlace (towerFieldConstants (FixedFieldInfDelta (partner al H))) (FixedFieldInfDelta (partner al H)),
        (∀ (V : ValuationSubring (M ka₂ K₂ l)) (P : HPlace (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H)),
          P.1 = restrictValuationSubring (FixedFieldInfDelta H) V → (β P).1 = restrictValuationSubring (FixedFieldInfDelta (partner al H)) (be V)) →
        PartnerKummerCovers l _ _ _ _ β ∧ PartnerKummerCovers l _ _ _ _ β.symm

theorem preservesPrincipalDivisors_of_towerFields (hL2 : ReducedPrincipalDivisorsGenerate) (hgb : KummerGenusLowerBound) (hP : PrimeDegreeFunctionLemma) (hpr : PrimeDegreesGenerate)
    (hdm : PlaceBijectionPreservesDegree) (hfld : ConstantExtensionIsFunctionField₃) (hprin : PrincipalDivisorsOnPlaces) (hsurj : PlaceRestrictionSurjective₂) (hop : PartnerSubgroupIsOpen)
    (hbeta : InducedPlaceBijection₂) (hbin : PartnerKummerCoversBothWays) : PreservesPrincipalDivisorsOddChar := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hp hp2 hH hK hA H hHo D D' hDD'
  have hH0 := hH
  obtain ⟨hl, hc1, hc2, -, hF₁, hF₂, -⟩ := hH0
  have hHo' := hop l ka₁ ka₂ K₁ K₂ al H hHo
  obtain ⟨hac2, hff2, hlk2⟩ := hfld p l ka₂ K₂ hl hc2 hF₂ H hHo
  obtain ⟨hac1, hff1, hlk1⟩ := hfld p l ka₁ K₁ hl hc1 hF₁ (partner al H) hHo'
  obtain ⟨β, hβ⟩ := hbeta p l ka₁ ka₂ K₁ K₂ al z z' be hH hA H hHo
  obtain ⟨hin, hin'⟩ := hbin p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hH hK hA H hHo β hβ
  have hrel : DivisorOnPlacesOverConstants (FixedFieldInfDelta (partner al H)) D' = Finsupp.domCongr β (DivisorOnPlacesOverConstants (FixedFieldInfDelta H) D) := by
    ext P'
    obtain ⟨P, rfl⟩ := β.surjective P'
    obtain ⟨V, hV⟩ := hsurj p l ka₂ K₂ hl hF₂ H hHo P
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
    show D' (β P).1 = D P.1
    rw [hβ V P hV, hV, hDD' V]
  have htop : D ⊤ = D' ⊤ := by
    have e := hDD' ⊤
    rw [hA.1, restrictValuationSubring_top, restrictValuationSubring_top] at e
    exact e
  have einv : ∀ X : HDiv (towerFieldConstants (FixedFieldInfDelta H)) (FixedFieldInfDelta H),
      Finsupp.domCongr β.symm (Finsupp.domCongr β X) = X := by
    intro X
    rw [← Finsupp.domCongr_symm]; exact (Finsupp.domCongr β).symm_apply_apply X
  rw [hprin p l ka₂ K₂ hl hF₂ H hHo D, hprin p l ka₁ K₁ hl hF₁ (partner al H) hHo' D', hrel,
    ← htop]
  constructor
  · rintro ⟨h0, hpr0⟩
    exact ⟨h0, domCongr_mem_principal_of_mem_principal hL2 hgb hP hpr hdm l hl _ _ _ _ hff2 hff1 hlk2 hlk1 β hin _ hpr0⟩
  · rintro ⟨h0, hpr0⟩
    refine ⟨h0, ?_⟩
    have h := domCongr_mem_principal_of_mem_principal hL2 hgb hP hpr hdm l hl _ _ _ _ hff1 hff2 hlk1 hlk2 β.symm hin' _ hpr0
    rw [einv] at h
    exact h

end G
end PadicSections

end
