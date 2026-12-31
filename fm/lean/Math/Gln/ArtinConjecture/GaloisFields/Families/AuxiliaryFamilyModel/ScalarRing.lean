import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main IsLocalRing

theorem ringsO : RingsO := by
  intro B c _
  have := B.fp
  have e : ArtinGalois.Fam.Oof B c.Ep = LocalLiftingRing.OE (l := B.p) c.Ep := rfl
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, ha, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have a : (B.p : LocalLiftingRing.OE (l := B.p) c.Ep) ∈ IsLocalRing.maximalIdeal _ := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  obtain ⟨hnoe, hic, -⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hl' : IsLocalRing c.O := hl
  obtain ⟨⟨hd0, hdvr, ha', -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
  have hC : ArtinSoluble.CA.IsCNL c.O := @ArtinSoluble.CA.IsCNL.mk _ _ hl' hnoe ha'
  have hN : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal c.O := ⟨⟩
  refine ⟨hN, (ArtinGalois.Fam.Oof B c.Ep).subtype.charZero, ?_⟩
  exact (CharP.charP_iff_prime_eq_zero B.fp.out).2 ((IsLocalRing.residue_eq_zero_iff _).2 a)

end ArtinGaloisProofs.DeformationModelRings
