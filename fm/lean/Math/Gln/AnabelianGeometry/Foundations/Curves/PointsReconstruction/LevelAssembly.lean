import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part03
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part04
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.ConstantFieldLevel
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.SupportBijectionZMod

noncomputable section
namespace PadicSections

def G.HoldsAtOpenSubgroupLevel (P : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂]
    [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l) (z : ℕ → G.M ka₂ K₂ l) (z' : ℕ → G.M ka₁ K₁ l)
    (H : Subgroup (G.Gal ka₂ K₂ l)), Prop) : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l) (z z'), G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    G.ConjKummerRelationProps al z z' → ∀ H : Subgroup (G.Gal ka₂ K₂ l), G.IsOpenSub H → P l ka₁ ka₂ K₁ K₂ al z z' H

def G.KummerRelationAtEveryLevel : Prop :=
  G.HoldsAtOpenSubgroupLevel fun l _ _ _ _ _ _ _ _ _ _ _ _ al z z' H => ∀ j, G.KummerRelation (l ^ j) (G.PrimePowerLevelRelation al z z' H j)

def G.FrobeniusHypothesesBothWays : Prop :=
  G.HoldsAtOpenSubgroupLevel fun l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' H =>
    letI := G.FixedFieldConstantsAlgebra H
    letI := G.FixedFieldConstantsAlgebra (G.partner al H)
    G.AFrobHyp (k := G.AkM ka₂ K₂ l) (k' := G.AkM ka₁ K₁ l) l (G.PrimePowerLevelRelation al z z' H) ∧
      G.AFrobHyp (k := G.AkM ka₁ K₁ l) (k' := G.AkM ka₂ K₂ l) l
        (fun j f' f => G.PrimePowerLevelRelation al z z' H j f f')

def G.LevelSupportInclusion : Prop :=
  G.HoldsAtOpenSubgroupLevel fun l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' H =>
    letI := G.FixedFieldConstantsAlgebra H
    letI := G.FixedFieldConstantsAlgebra (G.partner al H)
    ∀ _ : Fact l.Prime, G.DivisorIsoKeepsSupports (k := G.AkM ka₂ K₂ l) (k' := G.AkM ka₁ K₁ l) l
      (G.PrimePowerLevelRelation al z z' H 1)


def G.LevelPlaceBijectionUnit : Prop :=
  G.HoldsAtOpenSubgroupLevel fun l _ _ _ _ _ _ _ _ _ _ _ _ al z z' H =>
    ∃ (b : G.APl (G.FixedFieldInfDelta H) ≃ G.APl (G.FixedFieldInfDelta (G.partner al H))) (u : (ZMod l)ˣ),
      G.ALevOut al z z' H b u

def G.LevelPicTorsionCardEq : Prop :=
  G.HoldsAtOpenSubgroupLevel fun l _ _ _ _ _ _ _ _ _ _ _ _ al _ _ H =>
    G.valuationPicZeroTorsionCard (G.FixedFieldInfDelta H) l = G.valuationPicZeroTorsionCard (G.FixedFieldInfDelta (G.partner al H)) l

def G.PlaceBijectionsGlue : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l) (z z'), G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    G.ConjKummerRelationProps al z z' →
    (∀ H : Subgroup (G.Gal ka₂ K₂ l), G.IsOpenSub H →
      ∃ (b : G.APl (G.FixedFieldInfDelta H) ≃ G.APl (G.FixedFieldInfDelta (G.partner al H))) (u : (ZMod l)ˣ),
        G.ALevOut al z z' H b u) →
    (∀ H : Subgroup (G.Gal ka₂ K₂ l), G.IsOpenSub H →
      G.valuationPicZeroTorsionCard (G.FixedFieldInfDelta H) l = G.valuationPicZeroTorsionCard (G.FixedFieldInfDelta (G.partner al H)) l) →
    ∃ be, G.LevelwisePlaceMatchingProps al z z' be

theorem G.refinedSecondStep_of (h1 : G.LevelPlaceBijectionUnit) (h2 : G.LevelPicTorsionCardEq) (h3 : G.PlaceBijectionsGlue) :
    G.RefinedSecondStep := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' hH hK
  exact h3 l ka₁ ka₂ K₁ K₂ al z z' hH hK (h1 l ka₁ ka₂ K₁ K₂ al z z' hH hK)
    (h2 l ka₁ ka₂ K₁ K₂ al z z' hH hK)


theorem G.aLevel5_of (hk : G.ConstantsAlgClosed) (hf : G.LevelIsFunctionField) (hr : G.KummerRelationAtEveryLevel)
    (hfr : G.FrobeniusHypothesesBothWays) (hs : G.LevelSupportInclusion) (h5 : G.SupportPreservingIsoMonomialZMod) (hlin : G.DivisorModIsoOverFiniteFieldClosure)
    (hinf : G.InfinitelyManyPlaces) (hbr : G.PlacesToValuationSubrings) (h1 : G.DivisorDivisibilityTransfer) : G.LevelPlaceBijectionUnit := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' hH hK H hHo
  obtain ⟨hl, hl1, hl2, _, hF1, hF2, _⟩ := id hH
  haveI : Fact l.Prime := ⟨hl⟩
  have hPo : G.IsOpenSub (G.partner al H) := by
    unfold G.IsOpenSub G.partner
    rw [Subgroup.coe_map]
    exact al.toHomeomorph.isOpenMap _ hHo
  letI := G.FixedFieldConstantsAlgebra H
  letI := G.FixedFieldConstantsAlgebra (G.partner al H)
  obtain ⟨hc2, hb2, hn2⟩ := hk ka₂ K₂ l hF2
  obtain ⟨hc1, hb1, hn1⟩ := hk ka₁ K₁ l hF1
  haveI := hc2
  haveI := hc1
  have hFF := hf ka₂ K₂ l hl hl2 hF2 H hHo
  have hFF' := hf ka₁ K₁ l hl hl1 hF1 (G.partner al H) hPo
  have hR := hr l ka₁ ka₂ K₁ K₂ al z z' hH hK H hHo
  obtain ⟨hA, hB⟩ := hfr l ka₁ ka₂ K₁ K₂ al z z' hH hK H hHo
  have hR1 : G.KummerRelation l (G.PrimePowerLevelRelation al z z' H 1) := by simpa using hR 1
  have hA1 : G.ConditionAtPrimeL (k := G.AkM ka₂ K₂ l) (k' := G.AkM ka₁ K₁ l) l (G.PrimePowerLevelRelation al z z' H 1) :=
    fun f f' hff => ⟨h1 _ _ _ _ l hb2 hb1 (hn2 hl2) (hn1 hl1) hFF hFF' _ hA f f' hff,
      h1 _ _ _ _ l hb1 hb2 (hn1 hl1) (hn2 hl2) hFF' hFF _ hB f' f hff⟩
  have hL := hlin _ _ _ _ l hb2 hb1 (hn2 hl2) (hn1 hl1) hFF hFF' _ hR1 hA1
  haveI := hinf _ _ hFF
  haveI := hinf _ _ hFF'
  have hS := hs l ka₁ ka₂ K₁ K₂ al z z' hH hK H hHo ⟨hl⟩
  have hO := G.aOut_of_l l _ h5 hL hS
  exact hbr _ _ _ _ l hb2 hb1 hFF hFF' _ hO

theorem G.variantSecondStep_of (h1 : G.LevelPlaceBijectionUnit) (h2 : G.LevelPicTorsionCardEq) (h3 : G.PlaceBijectionsGlue) :
    G.VariantSecondStep :=
  G.refinedSecondStep_of h1 h2 h3

end PadicSections
end
