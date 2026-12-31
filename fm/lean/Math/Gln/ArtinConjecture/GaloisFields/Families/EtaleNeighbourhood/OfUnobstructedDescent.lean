import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.SimplePoint
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.f6_63u
open ArtinGalois.Fam

theorem etale_neighbourhood_of_unobstructed_descent
    (UD : ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
      ∀ {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L), C.IsUnobstructed₂ D.β (ι.comp y) → C.IsUnobstructed₂ D.β y)
    (hfin : HeckeSupportFiniteOverBase) (het : SeparableResidueExtEtaleLift) (hred : EtaleBaseChangeReduced) (hdesc : EtaleDescentAlongEtale) (huni : EtaleOverNormalUnibranch) (hF : OccurringPointsClosed) (h62 : SimplePointLifting) : SimplePointEtaleOverBase := by
  intro B D c H C hC b L _ _ y hs hyp
  exact core C hC hfin het hred hdesc huni hF h62 (fun ι y h => UD B D c H C hC ι y h) b L y hs hyp

end ArtinGaloisProofs.f6_63u
