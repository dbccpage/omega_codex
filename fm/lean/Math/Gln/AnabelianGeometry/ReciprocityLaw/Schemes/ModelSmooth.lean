import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
open AlgebraicGeometry IsLocalRing Polynomial

variable (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]

theorem exists_uniformiser [IsDedekindDomain A] (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ π ∈ q, π ≠ 0 ∧
      maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap A _ π} := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq
    (Localization.AtPrime q)
  obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime q)
  obtain ⟨⟨π, s⟩, hπ⟩ := IsLocalization.surj q.primeCompl x
  have h : Irreducible (algebraMap A (Localization.AtPrime q) π) :=
    hπ ▸ (irreducible_mul_isUnit (IsLocalization.map_units _ s)).2 hx
  refine ⟨π, ?_, fun h0 => h.ne_zero (by rw [h0, map_zero]), h.maximalIdeal_eq⟩
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q π).1 h.not_isUnit

theorem isUnramifiedAt_of_maximalIdeal_eq [CharZero k] [Algebra.FiniteType k A] {R : Type}
    [CommRing R] [Algebra k R] [Algebra R A] [IsScalarTower k R A] (q : Ideal A) [q.IsMaximal]
    (x : R) (hx : algebraMap R A x ∈ q)
    (h : maximalIdeal (Localization.AtPrime q) = Ideal.span {algebraMap A _ (algebraMap R A x)}) :
    Algebra.IsUnramifiedAt R q := by
  have : Algebra.FiniteType R A := .of_restrictScalars_finiteType k R A
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  rw [Algebra.isUnramifiedAt_iff_map_eq R (q.under R) q]
  constructor
  · have : Algebra.FiniteType k q.ResidueField := .trans (S := A) inferInstance inferInstance
    have : Module.Finite k q.ResidueField := finite_of_finite_type_of_isJacobsonRing _ _
    have : IsScalarTower k (q.under R).ResidueField q.ResidueField := .to₁₃₄ _ R _ _
    exact Algebra.isSeparable_tower_top_of_isSeparable k _ _
  · apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.2 fun y hy =>
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 hy
    · rw [h, Ideal.span_singleton_le_iff_mem, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ hx

theorem exists_isStandardSmooth_away [CharZero k] [IsDedekindDomain A] [Algebra.FiniteType k A]
    (q : Ideal A) [hm : q.IsMaximal] (hq : q ≠ ⊥) :
    ∃ f ∉ q, Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f) := by
  obtain ⟨π, hπ, h0, h⟩ := exists_uniformiser q hq
  have ht : Transcendental k π := fun ha =>
    hm.ne_top (q.eq_top_of_isUnit_mem hπ (ha.isIntegral.isUnit h0))
  let : Algebra k[X] A := (aeval π : k[X] →ₐ[k] A).toAlgebra
  have : IsScalarTower k k[X] A := .of_algHom (aeval π)
  have : FaithfulSMul k[X] A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 ht)
  have hX : algebraMap k[X] A X = π := aeval_X π
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType k k[X] A)
  have := isUnramifiedAt_of_maximalIdeal_eq k q (X : k[X]) (by rwa [hX]) (by rwa [hX])
  have : Algebra.IsEtaleAt k[X] q := .of_isUnramifiedAt_of_flat q
  obtain ⟨f, hf, he⟩ := Algebra.exists_etale_of_isEtaleAt (R := k[X]) q
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 he
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k k[X] :=
    .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv k (Fin 1))
  exact ⟨f, hf, .trans 1 0 k k[X] _⟩

variable (A) in
theorem smooth_of_isDedekindDomain [CharZero k] [IsDedekindDomain A] [Algebra.FiniteType k A]
    (h : ¬ IsField A) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine ⟨{f : A | Algebra.IsStandardSmoothOfRelativeDimension 1 k (Localization.Away f)}, ?_,
    fun f hf => (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2 hf⟩
  by_contra hne
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal (α := A) _ hne
  obtain ⟨f, hf, hs⟩ :=
    exists_isStandardSmooth_away k q (Ring.ne_bot_of_isMaximal_of_not_isField hq h)
  exact hf (hle (Ideal.subset_span hs))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes.Model
