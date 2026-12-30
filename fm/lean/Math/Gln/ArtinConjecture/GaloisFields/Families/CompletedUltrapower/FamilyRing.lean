import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinSoluble
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.F8_zero
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem TT_inj : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := fun _ _ h => 𝓕.inj
  ((FaithfulSMul.algebraMap_injective 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A))) h)

theorem finite_sW_of_module_finite [Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT] : (𝓕.sW).Finite := by
  let a := (𝓕.sW).toAlgebra
  let cm := (Algebra.TensorProduct.comm (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (SrW D c)).toRingEquiv
  refine Module.Finite.of_equiv_equiv (RingEquiv.refl (SrW D c)) cm.symm (RingHom.ext fun s => ?_)
  show (1 : 𝓕.TT) ⊗ₜ[WeightDiamondIwasawaAlgebra D c] s = cm.symm (s ⊗ₜ[WeightDiamondIwasawaAlgebra D c] (1 : 𝓕.TT))
  simp [cm]

theorem TT_residue
    (hd : ∃ 𝔪 : Ideal (integralClosure 𝓕.A (FractionRing 𝓕.A)), 𝔪.IsMaximal ∧
      ∀ a : integralClosure 𝓕.A (FractionRing 𝓕.A), ∃ o : c.O,
        a - algebraMap (WeightDiamondIwasawaAlgebra D c) _ (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) ∈ 𝔪) (t : 𝓕.TT) :
    ∃ o : c.O, ¬ IsUnit (t - algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)) := by
  obtain ⟨𝔪, h𝔪, hd⟩ := hd
  obtain ⟨o, ho⟩ := hd t
  refine ⟨o, fun hu => h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem _ ho ?_)⟩
  rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A))]
  exact hu

variable [IsDomain c.O] [IsDiscreteValuationRing c.O] [IsDomain c.WW] [IsDiscreteValuationRing c.WW] [CharZero c.O]
  [IsAdicComplete (IsLocalRing.maximalIdeal c.O) c.O] [Finite (IsLocalRing.ResidueField c.O)]
  [IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW]

theorem ultrapowerFamilyRing_normal_local_noetherian [IsFiniteZpModule B.p (WeightGroup D × Dg D)] [PComplete B.p c.O] [PComplete B.p c.WW]
    (hN : ArtinGalois.FA.UnramifiedExtensionNormality) (hmW : (IsLocalRing.maximalIdeal c.O).map (oW c) = IsLocalRing.maximalIdeal c.WW)
    {d : ℕ} (e : (WeightGroup D × Dg D) ≃ₜ* Multiplicative (Fin d → ℤ_[B.p]))
    [Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT] [IsIntegrallyClosed 𝓕.TT] [IsLocalRing 𝓕.TT]
    (hres : ∀ t : 𝓕.TT, ∃ o : c.O, ¬ IsUnit (t - algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o))) :
    IsDomain 𝓕.HeckeRingScalarExtension ∧ IsIntegrallyClosed 𝓕.HeckeRingScalarExtension ∧ IsLocalRing 𝓕.HeckeRingScalarExtension ∧ IsNoetherianRing 𝓕.HeckeRingScalarExtension := by
  let Φ : WeightDiamondIwasawaAlgebra D c ≃ₐ[c.O] MvPowerSeries (Fin d) c.O := ArtinSoluble.Iwasawa.coords c.O e
  let ΦW : SrW D c ≃ₐ[c.WW] MvPowerSeries (Fin d) c.WW := ArtinSoluble.Iwasawa.coords c.WW e
  let aT : Algebra (MvPowerSeries (Fin d) c.O) 𝓕.TT :=
    ((algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT).comp Φ.symm.toRingEquiv.toRingHom).toAlgebra
  have hT : ∀ r, algebraMap (MvPowerSeries (Fin d) c.O) 𝓕.TT (Φ r) = algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT r := fun r =>
    congrArg (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) (Φ.symm_apply_apply r)
  have : Module.Finite (MvPowerSeries (Fin d) c.O) 𝓕.TT :=
    Module.Finite.of_equiv_equiv Φ.toRingEquiv (RingEquiv.refl 𝓕.TT) (RingHom.ext hT)
  have : FaithfulSMul (MvPowerSeries (Fin d) c.O) 𝓕.TT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((TT_inj 𝓕).comp Φ.symm.injective)
  have hres' : ∀ t : 𝓕.TT, ∃ o : c.O,
      ¬ IsUnit (t - algebraMap (MvPowerSeries (Fin d) c.O) 𝓕.TT (MvPowerSeries.C o)) := fun t => by
    obtain ⟨o, ho⟩ := hres t
    refine ⟨o, ?_⟩
    have e1 : MvPowerSeries.C o = Φ (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) := (Φ.commutes o).symm
    rw [e1, hT]
    exact ho
  have hN' := hN c.O c.WW (oW c) hmW d 𝓕.TT hres'
  let aW : Algebra (MvPowerSeries (Fin d) c.O) (MvPowerSeries (Fin d) c.WW) :=
    (MvPowerSeries.map (oW c)).toAlgebra
  obtain ⟨E, -⟩ := exists_tensorEquiv (T := 𝓕.TT) (S := SrW D c)
    (S' := MvPowerSeries (Fin d) c.WW) Φ.toRingEquiv ΦW.toRingEquiv hT
    (fun r => (ArtinSoluble.Iwasawa.coords_mapCoeff e (oW c) r).symm)
  obtain ⟨hdom, hic, hloc⟩ := hN'
  let cm := (Algebra.TensorProduct.comm (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (SrW D c)).toRingEquiv
  refine ⟨E.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E.symm, E.symm.isLocalRing, ?_⟩
  have : IsNoetherianRing (SrW D c ⊗[WeightDiamondIwasawaAlgebra D c] 𝓕.TT) := IsNoetherianRing.of_finite (SrW D c) _
  exact isNoetherianRing_of_ringEquiv _ cm.symm

end ArtinGaloisProofs.F8_zero
