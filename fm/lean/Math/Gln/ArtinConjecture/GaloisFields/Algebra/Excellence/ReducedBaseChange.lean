import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.CompletedLocalRingReduced
open TensorProduct

theorem isReduced_quot {B : Type} [CommRing B] [IsReduced B] {e : B} (he : IsIdempotentElem e) :
    IsReduced (B ⧸ Ideal.span {1 - e}) := by
  constructor
  rintro x ⟨k, hk⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hk
  obtain ⟨c, hc⟩ := hk
  have h0 : (a * e) ^ (k + 1) = 0 := by
    rw [mul_pow, he.pow_succ_eq, pow_succ', ← hc]
    have : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    rw [mul_assoc, mul_assoc, this, mul_zero, mul_zero]
  have h1 : a * e = 0 := IsReduced.eq_zero _ ⟨_, h0⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨a, by rw [mul_sub, mul_one, h1, sub_zero]⟩

attribute [local instance] FractionRing.liftAlgebra

theorem isReduced_tensor (S Sh R : Type) [CommRing S] [IsDomain S] [CharZero S] [CommRing Sh] [IsDomain Sh]
    [Algebra S Sh] [Module.Flat S Sh] [CommRing R] [IsDomain R] [Algebra S R] [Module.Finite S R]
    (hinj : Function.Injective (algebraMap S R)) : IsReduced (TensorProduct S Sh R) := by
  let K := FractionRing S
  let FR := FractionRing R
  let L := FractionRing Sh
  haveI : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).2 hinj
  haveI : FaithfulSMul S FR := (faithfulSMul_iff_algebraMap_injective S FR).2 (by
    rw [IsScalarTower.algebraMap_eq S R FR]
    exact (IsFractionRing.injective R FR).comp hinj)
  haveI : Algebra.IsAlgebraic S R := inferInstance
  haveI : Algebra.IsAlgebraic K FR := by
    have := (IsFractionRing.isAlgebraic_iff' S R FR).1 inferInstance
    exact ⟨fun _ ↦ (IsFractionRing.isAlgebraic_iff S K FR).1 (Algebra.IsAlgebraic.isAlgebraic _)⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective S K)
  haveI : Algebra.FormallyUnramified K FR := Algebra.FormallyUnramified.of_isSeparable K FR
  haveI : Algebra.FormallyUnramified S FR := Algebra.FormallyUnramified.comp S K FR
  haveI : Algebra.EssFiniteType S FR := inferInstance
  haveI : IsReduced (TensorProduct S L FR) := Algebra.FormallyUnramified.isReduced_of_field L _
  haveI : Module.Flat S FR := Module.Flat.trans S K FR
  let Φ : TensorProduct S Sh R →ₐ[S] TensorProduct S L FR :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom S Sh L) (IsScalarTower.toAlgHom S R FR)
  have hΦ : Function.Injective Φ := by
    have h1 : ⇑Φ = ⇑((LinearMap.rTensor FR (IsScalarTower.toAlgHom S Sh L).toLinearMap) ∘ₗ
        (LinearMap.lTensor Sh (IsScalarTower.toAlgHom S R FR).toLinearMap)) := by
      rw [LinearMap.rTensor_comp_lTensor]; rfl
    rw [h1, LinearMap.coe_comp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective Sh L)).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective R FR))
  exact isReduced_of_injective Φ hΦ

end ArtinGaloisProofs.CompletedLocalRingReduced
