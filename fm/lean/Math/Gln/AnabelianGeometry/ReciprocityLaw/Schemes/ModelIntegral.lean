import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
open TensorProduct

section algebra
open Polynomial
variable {k F : Type*} [Field k] [Field F] [Algebra k F] (h : algebraicClosure k F = ⊥)
include h

theorem irreducible_map {p : k[X]} (hm : p.Monic) (hp : Irreducible p) :
    Irreducible (p.map (algebraMap k F)) := by
  obtain ⟨q, hqm, hq, hqp⟩ := exists_monic_irreducible_factor (p.map (algebraMap k F))
    (mt (isUnit_map _).mp hp.not_isUnit)
  obtain ⟨r, rfl⟩ : ∃ r : k[X], r.map (algebraMap k F) = q := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    rw [← IntermediateField.mem_bot, ← h, mem_algebraicClosure_iff']
    exact isIntegral_coeff_of_dvd p q hm hqm hqp n
  have hr : Associated p r :=
    (hp.dvd_iff.mp ((map_dvd_map' _).mp hqp)).resolve_left (mt (isUnit_map _).mpr hq.not_isUnit)
  exact (hr.map (mapRingHom (algebraMap k F))).symm.irreducible hq

variable [CharZero k]

theorem isDomain_tensorProduct_of_finite (L : Type*) [Field L] [Algebra k L] [Module.Finite k L] :
    IsDomain (F ⊗[k] L) := by
  let b := Field.powerBasisOfFiniteOfSeparable k L
  let φ : F[X] →ₐ[F] F ⊗[k] L := aeval (Algebra.TensorProduct.includeRight b.gen)
  have hφ (p : k[X]) : φ (p.map (algebraMap k F)) = 1 ⊗ₜ aeval b.gen p := by
    rw [aeval_map_algebraMap, aeval_algHom_apply, Algebra.TensorProduct.includeRight_apply]
  have hs : Function.Surjective φ := by
    intro x
    induction x with
    | tmul a y =>
      obtain ⟨p, rfl⟩ := b.exists_eq_aeval' y
      exact ⟨a • p.map (algebraMap k F), by rw [map_smul, hφ, smul_tmul', smul_eq_mul, mul_one]⟩
    | add x y hx hy => exact φ.range.add_mem hx hy
  have hm := PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_map h (minpoly.monic b.isIntegral_gen) (minpoly.irreducible b.isIntegral_gen))
  have he := hm.eq_of_le (RingHom.ker_ne_top φ) (by simp [hφ])
  have : (RingHom.ker φ).IsPrime := he ▸ hm.isPrime
  exact (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toMulEquiv.isDomain

theorem isDomain_tensorProduct_of_finiteType (A : Type*) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : IsDomain (F ⊗[k] A) := by
  suffices NoZeroDivisors (A ⊗[k] F) by
    have := NoZeroDivisors.to_isDomain (A ⊗[k] F)
    exact (Algebra.TensorProduct.comm k F A).toMulEquiv.isDomain
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_contra! hne
  let b := Module.Basis.ofVectorSpace k F
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp ((b.baseChange A).repr.map_ne_zero_iff.mpr hne.1)
  obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp ((b.baseChange A).repr.map_ne_zero_iff.mpr hne.2)
  have hA : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, hm, hij⟩ : ∃ m : Ideal A, m.IsMaximal ∧
      (b.baseChange A).repr x i * (b.baseChange A).repr y j ∉ m := by
    by_contra! H
    refine mul_ne_zero hi hj (Ideal.mem_bot.mp ?_)
    rw [← hA.out Ideal.isRadical_bot]
    exact Ideal.mem_sInf.mpr fun m hm ↦ H m hm.2
  have : IsDomain ((A ⧸ m) ⊗[k] F) := by
    let _ := Ideal.Quotient.field m
    have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
    have := isDomain_tensorProduct_of_finite h (A ⧸ m)
    exact (Algebra.TensorProduct.comm k (A ⧸ m) F).toMulEquiv.isDomain
  let φ := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k m) (AlgHom.id k F)
  have hφ (z : A ⊗[k] F) (i) :
      Ideal.Quotient.mkₐ k m ((b.baseChange A).repr z i) = (b.baseChange (A ⧸ m)).repr (φ z) i := by
    induction z with
    | tmul a z => simp [φ, -Ideal.Quotient.mkₐ_eq_mk]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  apply hij
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_mul, hφ, hφ]
  rcases mul_eq_zero.mp (show φ x * φ y = 0 by rw [← map_mul, hxy, map_zero]) with H | H <;>
    simp [H]

theorem isDomain_tensorProduct (K : Type*) [CommRing K] [IsDomain K] [Algebra k K] :
    IsDomain (F ⊗[k] K) := by
  suffices NoZeroDivisors (F ⊗[k] K) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy ↦ ?_⟩
  obtain ⟨A, hA, hx⟩ := exists_fg_and_mem_baseChange x
  obtain ⟨B, hB, hy⟩ := exists_fg_and_mem_baseChange y
  let φ := Algebra.TensorProduct.map (AlgHom.id F F) (A ⊔ B).val
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap (A ⊔ B).val.toLinearMap Subtype.val_injective
  have H (C : Subalgebra k K) (hC : C ≤ A ⊔ B) : ∀ z ∈ C.baseChange F, ∃ w, φ w = z := by
    rintro _ ⟨z, rfl⟩
    refine ⟨Algebra.TensorProduct.map (AlgHom.id F F) (Subalgebra.inclusion hC) z, ?_⟩
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  obtain ⟨x, rfl⟩ := H A le_sup_left x hx
  obtain ⟨y, rfl⟩ := H B le_sup_right y hy
  have := (Subalgebra.fg_iff_finiteType _).mp (hA.sup hB)
  have := isDomain_tensorProduct_of_finiteType h ↥(A ⊔ B)
  simpa only [← map_mul, map_eq_zero_iff φ hφ, mul_eq_zero] using hxy

end algebra

open CategoryTheory Limits AlgebraicGeometry

theorem geometricallyIntegral_of_isDominant {k F : Type} [Field k] [CharZero k] [Field F]
    [Algebra k F] (h : algebraicClosure k F = ⊥) {X : Scheme.{0}} [IsReduced X]
    (f : X ⟶ Spec (.of k)) (η : Spec (.of F) ⟶ X) [IsDominant η]
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k F))) : GeometricallyIntegral f := by
  refine ⟨geometrically_iff_of_commRing.mpr fun K _ _ Y p q H ↦ ?_⟩
  have : Flat p := MorphismProperty.of_isPullback H.flip inferInstance
  have := IsSchemeTheoreticallyDominant.of_isDominant η
  have := isDomain_tensorProduct h K
  have H' := (IsPullback.of_hasPullback η p).paste_vert H
  rw [hη] at H'
  have e : pullback η p ≅ Spec (.of (F ⊗[k] K)) := H'.isoPullback ≪≫ pullbackSpecIso k F K
  let η' := e.inv ≫ pullback.snd η p
  have : IsReduced Y := IsSchemeTheoreticallyDominant.isReduced η'
  have : IrreducibleSpace Y := by
    have := ((IrreducibleSpace.isIrreducible_univ _).image η' η'.continuous.continuousOn).closure
    rw [Set.image_univ, η'.denseRange.closure_eq] at this
    exact (irreducibleSpace_def _).mpr this
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
