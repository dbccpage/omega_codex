import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct nonZeroDivisors
open ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.WeightAlgebraDensity

theorem mem_range_of_integral {R A K L : Type} [CommRing R] [CommRing A] [Field K] [IsAlgClosed K] [Field L]
    (ι : K →+* L) (β : R →+* A) (hβ : β.IsIntegral) (ψ : A →+* L) (hR : ∀ r, ψ (β r) ∈ ι.range) (a : A) :
    ψ a ∈ ι.range := by
  obtain ⟨p, hm, hp⟩ := hβ a
  have hl : p.map (ψ.comp β) ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hR _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hm.map _)
  refine (IsAlgClosed.splits q).mem_range_of_isRoot hqm.ne_zero ?_
  rw [hq, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, hp, map_zero]

theorem exists_inj_free (S A : Type) [CommRing S] [IsDomain S] [CommRing A] [IsDomain A] [Algebra S A]
    [Module.Finite S A] (hinj : Function.Injective (algebraMap S A)) :
    ∃ (n : ℕ) (Φ : A →ₗ[S] (Fin n → S)), Function.Injective Φ := by
  classical
  haveI : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).2 hinj
  haveI : FaithfulSMul S (FractionRing A) := (faithfulSMul_iff_algebraMap_injective S _).2 (by
    rw [IsScalarTower.algebraMap_eq S A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp hinj)
  letI : Algebra (FractionRing S) (FractionRing A) := FractionRing.liftAlgebra S _
  haveI : IsScalarTower S (FractionRing S) (FractionRing A) := FractionRing.isScalarTower_liftAlgebra S _
  haveI : Algebra.IsIntegral S A := Algebra.IsIntegral.of_finite S A
  haveI : Algebra.IsAlgebraic S A := Algebra.IsIntegral.isAlgebraic
  haveI : FiniteDimensional (FractionRing S) (FractionRing A) := Module.Finite.of_isLocalization S A S⁰
  let bK := Module.finBasis (FractionRing S) (FractionRing A)
  let n := Module.finrank (FractionRing S) (FractionRing A)
  let c : FractionRing A →ₗ[S] (Fin n → FractionRing S) := (bK.equivFun.toLinearMap).restrictScalars S
  let j : A →ₗ[S] FractionRing A := (IsScalarTower.toAlgHom S A (FractionRing A)).toLinearMap
  let Ψ : A →ₗ[S] (Fin n → FractionRing S) := c ∘ₗ j
  have hΨ : Function.Injective Ψ := bK.equivFun.injective.comp (IsFractionRing.injective A (FractionRing A))
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := A)
  let vals : Finset (FractionRing S) := s.biUnion fun a => Finset.univ.image fun i => Ψ a i
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset S⁰ vals
  let ι' : (Fin n → S) →ₗ[S] (Fin n → FractionRing S) :=
    LinearMap.pi fun i => (Algebra.linearMap S (FractionRing S)) ∘ₗ LinearMap.proj i
  have hι' : Function.Injective ι' := fun x y h => funext fun i =>
    IsFractionRing.injective S (FractionRing S) (congrFun h i)
  let Ψ' : A →ₗ[S] (Fin n → FractionRing S) := (d : S) • Ψ
  have hd0 : algebraMap S (FractionRing S) (d : S) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).2 (nonZeroDivisors.ne_zero d.2)
  have hΨ' : Function.Injective Ψ' := fun a b h => hΨ (funext fun i => by
    have := congrFun h i
    simp only [Ψ', LinearMap.smul_apply, Pi.smul_apply, Algebra.smul_def] at this
    exact mul_left_cancel₀ hd0 this)
  have hle : LinearMap.range Ψ' ≤ LinearMap.range ι' := by
    rw [LinearMap.range_eq_map, ← hs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hi : ∀ i, IsLocalization.IsInteger S ((d : S) • Ψ a i) := fun i =>
      hd _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
    refine ⟨fun i => (hi i).choose, funext fun i => ?_⟩
    simp only [ι', LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Algebra.linearMap_apply]
    rw [(hi i).choose_spec]
    rfl
  let E := LinearEquiv.ofInjective ι' hι'
  refine ⟨n, E.symm.toLinearMap ∘ₗ Ψ'.codRestrict (LinearMap.range ι') (fun a => hle ⟨a, rfl⟩), ?_⟩
  intro a b h
  apply hΨ'
  have := congrArg Subtype.val (E.symm.injective h)
  exact this

theorem tensor_props (hN : ArtinGalois.FA.NormalDomainTensorNormal)
    {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (f : O →+* W) (hf : (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W) (d : ℕ)
    {S SW A : Type} [CommRing S] [CommRing SW] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (Φ : S ≃+* MvPowerSeries (Fin d) O) (ΦW : SW ≃+* MvPowerSeries (Fin d) W) (σ : S →+* SW)
    (hσ : ∀ s, ΦW (σ s) = MvPowerSeries.map f (Φ s)) (β : S →+* A) (hβ : Function.Injective β)
    (hfin : β.Finite) :
    IsReduced (Via β ⊗[S] Via σ) ∧
    (∀ w : Via σ, w ≠ 0 →
      (Algebra.TensorProduct.includeRight (R := S) (A := Via β) (B := Via σ) w) ∈ (Via β ⊗[S] Via σ)⁰) ∧
    (∀ a : Via β, a ≠ 0 →
      (Algebra.TensorProduct.includeLeftRingHom (R := S) (A := Via β) (B := Via σ) a) ∈ (Via β ⊗[S] Via σ)⁰) ∧
    (Algebra.TensorProduct.includeRight (R := S) (A := Via β) (B := Via σ)).toRingHom.Finite := by
  haveI : IsDomain S := Φ.toMulEquiv.isDomain
  haveI : IsDomain SW := ΦW.toMulEquiv.isDomain
  haveI : IsDomain (Via σ) := inferInstanceAs (IsDomain SW)
  haveI : IsDomain (Via β) := inferInstanceAs (IsDomain A)
  haveI : IsIntegrallyClosed (Via β) := inferInstanceAs (IsIntegrallyClosed A)
  haveI : Module.Finite S (Via β) := hfin
  have hred : IsReduced (Via β ⊗[S] Via σ) := by
    letI aA : Algebra (MvPowerSeries (Fin d) O) (Via β) :=
      ((show S →+* Via β from β).comp Φ.symm.toRingHom).toAlgebra
    have hT : ∀ r, algebraMap (MvPowerSeries (Fin d) O) (Via β) (Φ r) = algebraMap S (Via β) r := fun r =>
      congrArg β (Φ.symm_apply_apply r)
    haveI : Module.Finite (MvPowerSeries (Fin d) O) (Via β) :=
      Module.Finite.of_equiv_equiv Φ (RingEquiv.refl _) (RingHom.ext hT)
    haveI : FaithfulSMul (MvPowerSeries (Fin d) O) (Via β) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (hβ.comp Φ.symm.injective)
    obtain ⟨hr, -⟩ := hN O W f hf d (Via β)
    letI aW : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    letI iσ : Algebra S SW := σ.toAlgebra
    obtain ⟨E, -⟩ := ArtinGaloisProofs.F8_zero.exists_tensorEquiv (R := S) (R' := MvPowerSeries (Fin d) O) (T := Via β) (S := SW)
      (S' := MvPowerSeries (Fin d) W) Φ ΦW hT (fun r => (hσ r).symm)
    exact isReduced_of_injective (E.toRingHom : Via β ⊗[S] Via σ →+* _) E.injective
  have hfl : σ.Flat := by
    have h1 : (MvPowerSeries.map f : MvPowerSeries (Fin d) O →+* MvPowerSeries (Fin d) W).Flat :=
      ArtinGalois.FA.powerSeriesExtensionFlat_holds O W f hf d
    have e : σ = (ΦW.symm.toRingHom.comp (MvPowerSeries.map f)).comp Φ.toRingHom := RingHom.ext fun s => by
      apply ΦW.injective
      simp [hσ]
    rw [e]
    exact ((RingHom.Flat.of_bijective (f := Φ.toRingHom) Φ.bijective).comp h1).comp
      (RingHom.Flat.of_bijective (f := ΦW.symm.toRingHom) ΦW.symm.bijective)
  haveI : Module.Flat S (Via σ) := hfl
  have nzd : ∀ x : Via β ⊗[S] Via σ, (∀ t, t * x = 0 → t = 0) → x ∈ (Via β ⊗[S] Via σ)⁰ := fun x hx =>
    mem_nonZeroDivisors_iff.2 ⟨fun t ht => hx t (by rw [mul_comm]; exact ht), hx⟩
  refine ⟨hred, fun w hw => nzd _ fun t ht => ?_, fun a ha => nzd _ fun t ht => ?_, ?_⟩
  · obtain ⟨n, Ψ, hΨ⟩ := exists_inj_free S (Via β) hβ
    have hR := Module.Flat.rTensor_preserves_injective_linearMap (M := Via σ) Ψ hΨ
    have hM : Function.Injective (LinearMap.mulRight S w) := fun x y h => mul_right_cancel₀ hw h
    have hL := Module.Flat.lTensor_preserves_injective_linearMap (M := Fin n → S) _ hM
    have key : ∀ t : Via β ⊗[S] Via σ, LinearMap.rTensor (Via σ) Ψ
        (t * Algebra.TensorProduct.includeRight (R := S) (A := Via β) (B := Via σ) w) =
        LinearMap.lTensor (Fin n → S) (LinearMap.mulRight S w) (LinearMap.rTensor (Via σ) Ψ t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, map_add]
    apply hR
    apply hL
    rw [← key, ht]
    simp
  · have hM : Function.Injective (LinearMap.mulRight S a) := fun x y h => mul_right_cancel₀ ha h
    have hR := Module.Flat.rTensor_preserves_injective_linearMap (M := Via σ) _ hM
    have key : ∀ t : Via β ⊗[S] Via σ,
        t * Algebra.TensorProduct.includeLeftRingHom (R := S) (A := Via β) (B := Via σ) a =
        LinearMap.rTensor (Via σ) (LinearMap.mulRight S a) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x v => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [add_mul, map_add, hx, hy]
    apply hR
    rw [← key, ht]
    simp
  · letI := (Algebra.TensorProduct.includeRight (R := S) (A := Via β) (B := Via σ)).toRingHom.toAlgebra
    let cm := (Algebra.TensorProduct.comm S (Via β) (Via σ)).toRingEquiv
    refine Module.Finite.of_equiv_equiv (RingEquiv.refl (Via σ)) cm.symm (RingHom.ext fun s => ?_)
    show (1 : Via β) ⊗ₜ[S] s = cm.symm (s ⊗ₜ[S] (1 : Via β))
    simp [cm]

theorem includeLeft_eq_includeRight_on_base {S A SW : Type} [CommRing S] [CommRing A] [CommRing SW] (β : S →+* A) (σ : S →+* SW) (r : S) :
    Algebra.TensorProduct.includeLeftRingHom (R := S) (A := Via β) (B := Via σ) (β r) =
      Algebra.TensorProduct.includeRight (R := S) (A := Via β) (B := Via σ) (σ r) :=
  (Algebra.TensorProduct.algebraMap_apply (R := S) (A := Via β) (B := Via σ) r).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' (R := S) (A := Via β) (B := Via σ) r)

end ArtinGaloisProofs.WeightAlgebraDensity
