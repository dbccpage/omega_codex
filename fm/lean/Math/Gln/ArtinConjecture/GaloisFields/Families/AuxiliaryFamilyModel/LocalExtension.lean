import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.FiniteDomainLocal
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.NormalLocalDomain
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ClassicalPoints
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CompleteNormalBases
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main IsLocalRing

theorem p_nonunit {B : ArtinGalois.Fam.Base} (c : ArtinGalois.Fam.Coef B) : ¬ IsUnit (B.p : c.O) := by
  have := B.fp
  have : FiniteDimensional ℚ_[B.p] c.Ep := c.fin
  obtain ⟨-, -, -, -, hl, -, hm⟩ := LocalLiftingRing.oEx B.p c.Ep this
  have a : (B.p : LocalLiftingRing.OE (l := B.p) c.Ep) ∈ IsLocalRing.maximalIdeal _ := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
  exact (mem_maximalIdeal _).1 a

set_option maxHeartbeats 800000 in
theorem ringsW_of (hI : HeckeToWeightInjective) : RingsW := by
  intro B Δ c G hF
  have hfp : Fact B.p.Prime := B.fp
  obtain ⟨hdom, hdvr, hcomp, hres, -, -, hdomW, hdvrW, hcompW, hmW, -⟩ := (ArtinGalois.Fam.coefficientRingProperties_holds B c).1
  have hcWi : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcompW
  have : CharZero c.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  have hp : ¬ IsUnit (B.p : c.O) := ArtinGaloisProofs.DeformationModelRings.p_nonunit c
  have hpW : (B.p : c.WW) ∈ IsLocalRing.maximalIdeal c.WW := by
    rw [← hmW, show (B.p : c.WW) = ArtinGalois.Fam.oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hp)
  have : ArtinSoluble.PComplete B.p c.O := ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ((IsLocalRing.mem_maximalIdeal _).2 hp)
  have : ArtinSoluble.PComplete B.p c.WW := ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) hpW
  obtain ⟨m, ⟨eW⟩⟩ := (ArtinGalois.Fam.weightRingImplication_holds ArtinGalois.Fam.coefficientRingProperties_holds B G.D c).1
  obtain ⟨e⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := G.D.r) eW
  have : ArtinSoluble.IsFiniteZpModule B.p (ArtinGalois.Fam.WeightGroup G.D × ArtinGalois.Fam.Dg G.D) := ArtinGaloisProofs.F8_zero.zpFinite e
  have : IsNoetherianRing (ArtinGalois.Fam.SrW G.D c) := inferInstance
  have : IsLocalRing (ArtinGalois.Fam.SrW G.D c) := inferInstance
  have : IsAdicComplete (maximalIdeal (ArtinGalois.Fam.SrW G.D c)) (ArtinGalois.Fam.SrW G.D c) := inferInstance
  have hoW : IsLocalHom (ArtinGalois.Fam.oW c) := ⟨fun x hx => by
    by_contra hn
    have : ArtinGalois.Fam.oW c x ∈ IsLocalRing.maximalIdeal c.WW := hmW ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)
    exact (mem_maximalIdeal _).1 this hx⟩
  have hSW : IsLocalHom (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) (ArtinGalois.Fam.SrW G.D c)) :=
    ArtinSoluble.Iwasawa.isLocalHom_mapCoeff (ArtinGalois.Fam.oW c)
  obtain ⟨hTn, -⟩ := ringsT G hF
  obtain ⟨hfin, -⟩ := tt_fin G.fam
  have : Algebra.IsIntegral (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT := Algebra.IsIntegral.of_finite _ _
  let _ : Algebra (ArtinGalois.Fam.SrW G.D c) G.fam.HeckeRingScalarExtension := G.fam.sW.toAlgebra
  have : Module.Finite (ArtinGalois.Fam.SrW G.D c) G.fam.HeckeRingScalarExtension := ArtinGaloisProofs.F8_zero.finite_sW_of_module_finite G.fam
  have : IsDomain G.fam.HeckeRingScalarExtension := (hF.f8_0 _ _ _ _ _ G.fam).1
  have : IsAdicComplete (maximalIdeal (ArtinGalois.Fam.SrW G.D c)) G.fam.HeckeRingScalarExtension := ArtinGaloisProofs.AdicCompleteApproximation.isAdicComplete_of_finite _ _
  obtain ⟨hlW, hnW, hcW, -, hmapW⟩ := complete_noetherian_local_of_finite_domain₂ (R := ArtinGalois.Fam.SrW G.D c) (T := G.fam.HeckeRingScalarExtension)
  refine ⟨@ArtinSoluble.CA.IsCNL.mk _ _ hlW hnW hcW, ⟨fun a ha => ?_⟩, hI G hF⟩
  have hcomm : ∀ x : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c, G.fam.toW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT x) =
      G.fam.sW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) (ArtinGalois.Fam.SrW G.D c) x) := fun x => by
    show (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT x) ⊗ₜ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c] (1 : ArtinGalois.Fam.SrW G.D c) =
      (1 : G.fam.TT) ⊗ₜ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c] (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) (ArtinGalois.Fam.SrW G.D c) x)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  by_contra hna
  let q := (maximalIdeal G.fam.HeckeRingScalarExtension).comap G.fam.toW
  have hcm : (q.comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT)).IsMaximal := by
    have hle : maximalIdeal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) ≤ q.comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT) := fun x hx => by
      show G.fam.toW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT x) ∈ maximalIdeal G.fam.HeckeRingScalarExtension
      rw [hcomm]
      refine hmapW (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun hu => ?_))
      exact (mem_maximalIdeal _).1 hx (isUnit_of_map_unit _ _ hu)
    have hne : q.comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT) ≠ ⊤ :=
      Ideal.comap_ne_top _ (Ideal.comap_ne_top _ (maximalIdeal.isMaximal G.fam.HeckeRingScalarExtension).ne_top)
    rw [← (maximalIdeal.isMaximal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)).eq_of_le hne hle]
    exact maximalIdeal.isMaximal _
  have hqm : q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q hcm
  have hq : q = maximalIdeal G.fam.TT := IsLocalRing.eq_maximalIdeal hqm
  have ha' : a ∈ q := hq ▸ (mem_maximalIdeal a).2 hna
  exact (mem_maximalIdeal _).1 ha' ha

end ArtinGaloisProofs.DeformationModelRings
