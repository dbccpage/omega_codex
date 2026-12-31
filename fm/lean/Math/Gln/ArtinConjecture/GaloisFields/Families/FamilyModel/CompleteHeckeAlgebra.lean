import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.HeckePolynomials
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AdicApproximation
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.BaseMap
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.rk_fam

theorem isAdicComplete_of_le_radical₂ {A : Type} [CommRing A] [IsNoetherianRing A] (I J : Ideal A) (hJI : J ≤ I) (hIJ : I ≤ J.radical)
    [hc : IsAdicComplete J A] : IsAdicComplete I A := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ (IsNoetherian.noetherian I)
  have hk' : I ^ (k + 1) ≤ J := (Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk
  have hpow : ∀ n, I ^ ((k + 1) * n) ≤ J ^ n := fun n => by rw [pow_mul]; exact Ideal.pow_right_mono hk' n
  have hJn : ∀ n, J ^ n ≤ I ^ n := fun n => Ideal.pow_right_mono hJI n
  have mem : ∀ (K : Ideal A) (n : ℕ) (x y : A), x ≡ y [SMOD (K ^ n • ⊤ : Submodule A A)] ↔ x - y ∈ K ^ n := by
    intro K n x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine hc.haus' x fun n => ?_
    have := (mem I ((k + 1) * n) x 0).1 (hx _)
    exact (mem J n x 0).2 (hpow n this)
  · obtain ⟨L, hL⟩ := hc.prec' (fun n => f ((k + 1) * n)) fun {m n} hmn => by
      have := (mem I _ _ _).1 (hf (Nat.mul_le_mul_left (k + 1) hmn))
      exact (mem J m _ _).2 (hpow m this)
    refine ⟨L, fun n => ?_⟩
    have h1 := (mem I n _ _).1 (hf (show n ≤ (k + 1) * n by nlinarith))
    have h2 := (mem J n _ _).1 (hL n)
    refine (mem I n _ _).2 ?_
    have := Ideal.add_mem _ h1 (hJn n h2)
    simpa using this

section
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}

theorem finite_baseChangedHeckeAlgebra (𝓕 : FamilyThroughAnchor 𝔊 φ) [Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT] :
    letI := Algebra.TensorProduct.rightAlgebra (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := ArtinGalois.Fam.SrW D c)
    Module.Finite (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := ArtinGalois.Fam.SrW D c)
  let e0 := Algebra.TensorProduct.comm (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c) 𝓕.TT
  let e : (ArtinGalois.Fam.SrW D c ⊗[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c] 𝓕.TT) ≃ₗ[ArtinGalois.Fam.SrW D c] 𝓕.HeckeRingScalarExtension :=
    { toFun := e0, invFun := e0.symm, map_add' := map_add e0, left_inv := e0.left_inv, right_inv := e0.right_inv,
      map_smul' := fun r x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b a =>
          simp only [RingHom.id_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, e0,
            Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [Algebra.algebraMap_self, RingHom.id_apply]
          show _ = ((1 : 𝓕.TT) ⊗ₜ r) * (a ⊗ₜ b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  exact Module.Finite.equiv e
theorem rings (F : FIn) (B : Base) (D : Datum B) (c : Coef B) :
    ∃ (_ : IsDomain c.O) (_ : IsDiscreteValuationRing c.O) (_ : IsDomain c.WW) (_ : IsDiscreteValuationRing c.WW),
      IsAdicComplete (maximalIdeal c.O) c.O ∧ IsAdicComplete (maximalIdeal c.WW) c.WW ∧
      (maximalIdeal c.O).map (ArtinGalois.Fam.oW c) = maximalIdeal c.WW ∧ ArtinSoluble.PComplete B.p c.O ∧ ArtinSoluble.PComplete B.p c.WW ∧
      ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) ∧ Finite (ResidueField c.O) := by
  obtain ⟨⟨hdO, hdvrO, hcO, hres, -, -, hdW, hdvrW, hcW, hmapW, -, -⟩, -⟩ := F.coefficientRingProperties₂ B c
  have hpO : ArtinSoluble.PComplete B.p c.O := ArtinGaloisProofs.F9_germ.coefficientRing_padicComplete F.coefficientRingProperties₂ c
  refine ⟨hdO, hdvrO, hdW, hdvrW, hcO, hcW, hmapW, hpO, ?_, ArtinGaloisProofs.F9_germ.zW F.weightRingProperties₂ D c, hres⟩
  refine @ArtinSoluble.PComplete.of_mem B.p c.WW _ (maximalIdeal c.WW) hcW ?_
  rw [← hmapW]
  have := Ideal.mem_map_of_mem (ArtinGalois.Fam.oW c) (ArtinSoluble.PComplete.mem_maximalIdeal B.p c.O)
  simpa using this
set_option maxHeartbeats 800000 in
theorem twFacts (F : FIn) (𝓕 : FamilyThroughAnchor 𝔊 φ) :
    (∀ [IsLocalRing 𝓕.HeckeRingScalarExtension], IsAdicComplete (maximalIdeal 𝓕.HeckeRingScalarExtension) 𝓕.HeckeRingScalarExtension) ∧ IsLocalHom (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension) := by
  obtain ⟨i1, i2, i3, i4, hcO, hcW, hmapW, i5, i6, i7, -⟩ := rings F B D c
  obtain ⟨hd, hic, hlo, hno, -⟩ := F.f80 B D c 𝔊 φ 𝓕
  obtain ⟨hfin, -, hloT, -⟩ := api F 𝓕
  let _ := Algebra.TensorProduct.rightAlgebra (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT) (B := ArtinGalois.Fam.SrW D c)
  have := hfin; have := hd; have := hlo; have := hno; have := hloT; have := hcO; have := hcW
  have := finite_baseChangedHeckeAlgebra 𝓕
  have hlocO : IsLocalHom (ArtinGalois.Fam.oW c) := ⟨fun o hu => by
    by_contra hn
    have : ArtinGalois.Fam.oW c o ∈ maximalIdeal c.WW := hmapW ▸ Ideal.mem_map_of_mem _ hn
    exact this hu⟩
  have hlocS : IsLocalHom (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c)) :=
    ArtinSoluble.Iwasawa.isLocalHom_mapCoeff (ArtinGalois.Fam.oW c)
  set J := (maximalIdeal (ArtinGalois.Fam.SrW D c)).map (algebraMap (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension) with hJdef
  have hJ : J ≤ maximalIdeal 𝓕.HeckeRingScalarExtension := by
    apply le_maximalIdeal
    intro htop
    have h1 : (⊤ : Submodule (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension) ≤ maximalIdeal (ArtinGalois.Fam.SrW D c) • ⊤ := by
      rw [Ideal.smul_top_eq_map, ← hJdef, htop, Submodule.restrictScalars_top]
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal (ArtinGalois.Fam.SrW D c)) ⊤ Module.Finite.fg_top h1
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    exact top_ne_bot this
  have hcW' : (maximalIdeal 𝓕.HeckeRingScalarExtension).comap (algebraMap (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension) = maximalIdeal (ArtinGalois.Fam.SrW D c) :=
    ((maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
      (Ideal.map_le_iff_le_comap.1 hJ)).symm
  have hint : Algebra.IsIntegral (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension := inferInstance
  have hrad : maximalIdeal 𝓕.HeckeRingScalarExtension ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hJP, hP⟩
    have hc : P.comap (algebraMap (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension) = maximalIdeal (ArtinGalois.Fam.SrW D c) :=
      ((maximalIdeal.isMaximal _).eq_of_le (Ideal.comap_ne_top _ hP.ne_top) (Ideal.map_le_iff_le_comap.1 hJP)).symm
    have hmax : (P.comap (algebraMap (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension)).IsMaximal := by
      rw [hc]; exact maximalIdeal.isMaximal _
    exact (IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hmax)).symm.le
  have hcplR : IsAdicComplete (maximalIdeal (ArtinGalois.Fam.SrW D c)) 𝓕.HeckeRingScalarExtension :=
    ArtinGaloisProofs.AdicCompleteApproximation.isAdicComplete_of_finite _ _
  have hcplJ : IsAdicComplete J 𝓕.HeckeRingScalarExtension := (IsAdicComplete.map_algebraMap_iff _ _).2 hcplR
  refine ⟨by intro _; exact isAdicComplete_of_le_radical₂ _ J hJ hrad, ⟨fun a ha => ?_⟩⟩
  by_contra hna
  have hcomp : (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension).comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT) =
      (algebraMap (ArtinGalois.Fam.SrW D c) 𝓕.HeckeRingScalarExtension).comp (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c)) := by
    ext s
    show (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT s) ⊗ₜ (1 : ArtinGalois.Fam.SrW D c) = (1 : 𝓕.TT) ⊗ₜ algebraMap _ _ s
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hQ : ((maximalIdeal 𝓕.HeckeRingScalarExtension).comap (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension)).comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT) = maximalIdeal (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) := by
    rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap, hcW', IsLocalRing.maximalIdeal_comap]
  have hintT : Algebra.IsIntegral (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT := inferInstance
  have hmax : (((maximalIdeal 𝓕.HeckeRingScalarExtension).comap (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension)).comap (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT)).IsMaximal := by
    rw [hQ]; exact maximalIdeal.isMaximal _
  have hQm := IsLocalRing.eq_maximalIdeal
    (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap ((maximalIdeal 𝓕.HeckeRingScalarExtension).comap (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension)) hmax)
  have haQ : a ∈ (maximalIdeal 𝓕.HeckeRingScalarExtension).comap (algebraMap 𝓕.TT 𝓕.HeckeRingScalarExtension) := by rw [hQm]; exact hna
  exact haQ ha
theorem flat_baseChangedIwasawaAlgebra (F : FIn) (B : Base) (D : Datum B) (c : Coef B) : Module.Flat (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c) := by
  obtain ⟨i1, i2, i3, i4, hcO, hcW, hmapW, i5, i6, i7, i8⟩ := rings F B D c
  have := hcO; have := hcW
  obtain ⟨m, ⟨e0⟩⟩ := (F.weightRingProperties₂ B D c).1
  have : IsMulTorsionFree (WeightGroup D) :=
    Function.Injective.isMulTorsionFree (e0 : WeightGroup D →* Multiplicative (Fin m → ℤ_[B.p])) e0.injective
  obtain ⟨d, ⟨E⟩⟩ := ArtinSoluble.IsFiniteZpModule.exists_basis (p := B.p) (WeightGroup D × Dg D)
  let Φ := ArtinSoluble.Iwasawa.coords c.O E
  let Ψ := ArtinSoluble.Iwasawa.coords c.WW E
  have nat : Ψ.toRingHom.comp (ArtinSoluble.Iwasawa.mapCoeff _ (ArtinGalois.Fam.oW c)) =
      (MvPowerSeries.map (ArtinGalois.Fam.oW c)).comp Φ.toRingHom := by
    apply ArtinSoluble.Iwasawa.ringHom_ext_basis E (Ideal.span (Set.range MvPowerSeries.X))
    · intro i
      simp only [RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_of]
      show Ψ (ArtinSoluble.Iwasawa.of c.WW (E.symm (Multiplicative.ofAdd (Pi.single i 1)))) - 1 ∈ _
      rw [ArtinSoluble.Iwasawa.coords_of_basis, add_sub_cancel_left]
      exact Ideal.subset_span ⟨i, rfl⟩
    · intro a
      simp only [RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_algebraMap]
      show Ψ (algebraMap _ _ (ArtinGalois.Fam.oW c a)) = MvPowerSeries.map (ArtinGalois.Fam.oW c) (Φ (algebraMap _ _ a))
      rw [AlgEquiv.commutes, AlgEquiv.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
        MvPowerSeries.map_C]
      simp
    · intro i
      simp [Φ, Ψ, ArtinSoluble.Iwasawa.coords_of_basis]
  have hflat : RingHom.Flat (MvPowerSeries.map (σ := Fin d) (ArtinGalois.Fam.oW c)) :=
    ArtinGalois.FA.powerSeriesExtensionFlat_holds c.O c.WW (ArtinGalois.Fam.oW c) hmapW d
  have heq : ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D × Dg D) (ArtinGalois.Fam.oW c) =
      Ψ.symm.toRingEquiv.toRingHom.comp ((MvPowerSeries.map (ArtinGalois.Fam.oW c)).comp Φ.toRingHom) := by
    rw [← nat]; ext x; simp
  show RingHom.Flat (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D × Dg D) (ArtinGalois.Fam.oW c))
  rw [heq]
  exact RingHom.Flat.comp (RingHom.Flat.comp (.of_bijective Φ.bijective) hflat) (.of_bijective Ψ.symm.bijective)
end

theorem gTW : WeightHeckeAlgebraCompleteFlat := by
  intro _ B D c 𝔊 φ 𝓕 F
  have := flat_baseChangedIwasawaAlgebra F B D c
  exact ⟨(twFacts F 𝓕).1, inferInstance, (twFacts F 𝓕).2⟩
end ArtinGaloisProofs.rk_fam
