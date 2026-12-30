import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.MonicPolynomial
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial IsLocalRing
open scoped TensorProduct
open DworkFamily.St (Ql)
namespace ArtinGaloisProofs.NormalisationBaseChange
open ArtinGalois.Fam

theorem flat_mapCoeff {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] (f : O →+* W)
    (hf : (maximalIdeal O).map f = maximalIdeal W) {G : Type} [CommGroup G] [TopologicalSpace G] {p : ℕ}
    [Fact p.Prime] [ArtinSoluble.PComplete p O] [ArtinSoluble.PComplete p W] {m : ℕ} (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p])) :
    (ArtinSoluble.Iwasawa.mapCoeff G f).Flat := by
  let Φ := ArtinSoluble.Iwasawa.coords O e
  let ΦW := ArtinSoluble.Iwasawa.coords W e
  have hfl : (MvPowerSeries.map (σ := Fin m) f).Flat := ArtinGalois.FA.powerSeriesExtensionFlat_holds O W f hf m
  have h : ArtinSoluble.Iwasawa.mapCoeff G f =
      ΦW.symm.toRingEquiv.toRingHom.comp ((MvPowerSeries.map f).comp Φ.toRingEquiv.toRingHom) := by
    ext x
    show _ = ΦW.symm (MvPowerSeries.map f (Φ x))
    rw [← ArtinSoluble.Iwasawa.coords_mapCoeff e f x]
    exact (ΦW.symm_apply_apply _).symm
  rw [h]
  exact RingHom.Flat.comp (RingHom.Flat.comp (.of_bijective Φ.bijective) hfl) (.of_bijective ΦW.symm.bijective)

variable {B : Base} {D : Datum B}

theorem norm_p_lt (c : Coef B) : ‖((B.p : c.O) : Ql B.p)‖ < 1 := by
  have : ((B.p : c.O) : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (B.p : ℚ_[B.p]) := by simp
  rw [this, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem oBr_inj (c : Coef B) : Function.Injective (integersToCompletedUnramified c) := fun _ _ h =>
  Subtype.ext ((algebraMap (Ql B.p) ℂ_[B.p]).injective (congrArg Subtype.val h))

theorem oW_injective (c : Coef B) : Function.Injective (oW c) := fun _ _ h =>
  Subtype.ext ((cstQ B.p).injective (congrArg Subtype.val h))

theorem charZero_SW (c : Coef B) {m : ℕ} [ArtinSoluble.PComplete B.p c.O] (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p]))
    [CharZero c.O] : CharZero (WeightIwasawaAlgebra D c) := by
  have hi : Function.Injective (algebraMap c.O (WeightIwasawaAlgebra D c)) := fun a b h => by
    have := congrArg (fun x => MvPowerSeries.constantCoeff (ArtinSoluble.Iwasawa.coords c.O e x)) h
    simpa [AlgEquiv.commutes, MvPowerSeries.algebraMap_apply] using this
  exact charZero_of_injective_ringHom hi

theorem norm_core {O W G : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] (f : O →+* W)
    (hf : (maximalIdeal O).map f = maximalIdeal W) [CommGroup G] [TopologicalSpace G] {p : ℕ}
    [Fact p.Prime] [ArtinSoluble.PComplete p O] [ArtinSoluble.PComplete p W] {m : ℕ} (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p]))
    (hN : ArtinGalois.FA.NormalDomainTensorNormal) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra (ArtinSoluble.Iwasawa O G) T] [Module.Finite (ArtinSoluble.Iwasawa O G) T]
    (hinj : Function.Injective (algebraMap (ArtinSoluble.Iwasawa O G) T)) :
    IsIntegrallyClosed (T ⊗[ArtinSoluble.Iwasawa O G] Via (ArtinSoluble.Iwasawa.mapCoeff G f)) := by
  let iS : Algebra (ArtinSoluble.Iwasawa O G) (Via (ArtinSoluble.Iwasawa.mapCoeff G f)) := inferInstance
  let Φ : ArtinSoluble.Iwasawa O G ≃ₐ[O] MvPowerSeries (Fin m) O := ArtinSoluble.Iwasawa.coords O e
  let ΦW : ArtinSoluble.Iwasawa W G ≃ₐ[W] MvPowerSeries (Fin m) W := ArtinSoluble.Iwasawa.coords W e
  letI aT : Algebra (MvPowerSeries (Fin m) O) T :=
    ((algebraMap (ArtinSoluble.Iwasawa O G) T).comp Φ.symm.toRingEquiv.toRingHom).toAlgebra
  have hT : ∀ r, algebraMap (MvPowerSeries (Fin m) O) T (Φ r) = algebraMap (ArtinSoluble.Iwasawa O G) T r := fun r =>
    congrArg (algebraMap (ArtinSoluble.Iwasawa O G) T) (Φ.symm_apply_apply r)
  haveI : Module.Finite (MvPowerSeries (Fin m) O) T :=
    Module.Finite.of_equiv_equiv Φ.toRingEquiv (RingEquiv.refl T) (RingHom.ext hT)
  haveI : FaithfulSMul (MvPowerSeries (Fin m) O) T :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hinj.comp Φ.symm.injective)
  letI aW : Algebra (MvPowerSeries (Fin m) O) (MvPowerSeries (Fin m) W) := (MvPowerSeries.map f).toAlgebra
  have hic := (hN O W f hf m T).2
  obtain ⟨E, -⟩ := @ArtinGaloisProofs.F8_zero.exists_tensorEquiv (ArtinSoluble.Iwasawa O G) (MvPowerSeries (Fin m) O) T
    (Via (ArtinSoluble.Iwasawa.mapCoeff G f)) (MvPowerSeries (Fin m) W) _ _ _ _ _ _ iS aT aW
    Φ.toRingEquiv ΦW.toRingEquiv hT (fun r => (ArtinSoluble.Iwasawa.coords_mapCoeff e f r).symm)
  exact IsIntegrallyClosed.of_equiv E.symm

end ArtinGaloisProofs.NormalisationBaseChange
