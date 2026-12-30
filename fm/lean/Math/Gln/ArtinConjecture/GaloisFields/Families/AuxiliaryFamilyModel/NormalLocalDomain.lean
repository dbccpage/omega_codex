import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.FiniteDomainLocal
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ClassicalPoints
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CompleteNormalBases
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main IsLocalRing

theorem tt_fin {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) :
    Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ IsIntegrallyClosed 𝓕.TT := by
  obtain ⟨W, C, -, rfl⟩ := 𝓕.can
  exact ArtinGaloisProofs.AnchorFamilyExistence.tt_finite ArtinGalois.Fam.coefficientRingProperties_holds (ArtinGalois.Fam.weightRingImplication_holds ArtinGalois.Fam.coefficientRingProperties_holds) 𝓕

theorem p_mem_O {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) : ¬ IsUnit (B.p : c.O) := by
  have := B.fp
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, -, -, -, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have a : (B.p : LocalLiftingRing.OE (l := B.p) c.Ep) ∈ IsLocalRing.maximalIdeal _ := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  exact (mem_maximalIdeal _).1 a

theorem ringsT : RingsT := by
  intro B Δ c G _
  have hfp : Fact B.p.Prime := B.fp
  obtain ⟨⟨hdom, hdvr, hcomp, hres, -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree G.D
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have : IsNoetherianRing (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) := inferInstance
  have : IsLocalRing (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) := inferInstance
  have : IsAdicComplete (maximalIdeal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)) (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) := inferInstance
  have hlh : IsLocalHom (ArtinSoluble.Iwasawa.aug c.O (ArtinGalois.Fam.WeightGroup G.D × ArtinGalois.Fam.Dg G.D)).toRingHom :=
    ⟨fun a h => (ArtinSoluble.Iwasawa.isUnit_iff a).2 h⟩
  have hresS : Finite (ResidueField (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)) :=
    Finite.of_injective _ (ResidueField.map (ArtinSoluble.Iwasawa.aug c.O (ArtinGalois.Fam.WeightGroup G.D × ArtinGalois.Fam.Dg G.D)).toRingHom).injective
  obtain ⟨hfin, hic⟩ := tt_fin G.fam
  have : IsAdicComplete (maximalIdeal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)) G.fam.TT := ArtinGaloisProofs.AdicCompleteApproximation.isAdicComplete_of_finite _ _
  obtain ⟨hl, hn, hcpl, hfr, hmap⟩ := complete_noetherian_local_of_finite_domain₂ (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) (T := G.fam.TT)
  have hN : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal G.fam.TT :=
    @ArtinSoluble.CA.IsNormalCompleteNoetherianLocal.mk _ _ (@ArtinSoluble.CA.IsCNL.mk _ _ hl hn hcpl) inferInstance hic
  have hinj := ArtinGaloisProofs.F8_cen.alg_inj G.fam
  have : CharZero (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) := (G.fam.x0.comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.A)).charZero
  have hcz : CharZero G.fam.TT := charZero_of_injective_algebraMap hinj
  let zpO : ℤ_[B.p] →+* c.O :=
    ((algebraMap ℚ_[B.p] (DworkFamily.St.Ql B.p)).comp PadicInt.Coe.ringHom).codRestrict (ArtinGalois.Fam.Oof B c.Ep) (ArtinGaloisProofs.f6_64.O_coe c)
  have hpS : (B.p : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) ∈ maximalIdeal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map (ArtinSoluble.Iwasawa.aug c.O (ArtinGalois.Fam.WeightGroup G.D × ArtinGalois.Fam.Dg G.D)).toRingHom
    rw [map_natCast] at this
    exact p_mem_O c this
  refine ⟨hN, hcz, ⟨(algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT).comp ((algebraMap c.O (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)).comp zpO)⟩, ?_,
    hfr hresS⟩
  have hpT : (B.p : G.fam.TT) ∈ maximalIdeal G.fam.TT := hmap (by
    simpa using Ideal.mem_map_of_mem (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT) hpS)
  exact (CharP.charP_iff_prime_eq_zero hfp.out).2 ((residue_eq_zero_iff _).2 hpT)

end ArtinGaloisProofs.DeformationModelRings
