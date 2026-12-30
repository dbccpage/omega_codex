import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial IntermediateField

theorem finite_over_rational_function_field : HilbertianFields.FiniteOverRationalFunctionField₂ := by
  intro k K _ _ _ _ tr
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  obtain ⟨j₀⟩ : Nonempty s := hs.nonempty_iff_transcendental.2 tr
  let F := adjoin k (((↑) : s → K) '' {j | j ≠ j₀})
  have tF : Transcendental F (j₀ : K) :=
    IntermediateField.transcendental_adjoin_iff.2 (hs.1.transcendental_adjoin (s := {j | j ≠ j₀}) fun h => h rfl)
  have inj : Function.Injective (aeval (j₀ : K) : F[X] →ₐ[F] K) := transcendental_iff_injective.1 tF
  let φ : RatFunc F →+* K := IsFractionRing.lift (g := (aeval (j₀ : K) : F[X] →ₐ[F] K).toRingHom) inj
  have hφ : ∀ p : F[X], φ (algebraMap F[X] (RatFunc F) p) = aeval (j₀ : K) p := fun p =>
    IsFractionRing.lift_algebraMap (g := (aeval (j₀ : K) : F[X] →ₐ[F] K).toRingHom) inj p
  have hC : ∀ c : F, φ (algebraMap F (RatFunc F) c) = (c : K) := fun c => (hφ (C c)).trans (aeval_C _ c)
  letI : Algebra (RatFunc F) K := φ.toAlgebra
  haveI : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun c => (hC c).symm
  haveI : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  haveI : Algebra.EssFiniteType (RatFunc F) K := Algebra.EssFiniteType.of_comp F (RatFunc F) K
  let B : Subalgebra k K := { φ.range with algebraMap_mem' := fun c => ⟨_, hC (algebraMap k F c)⟩ }
  have le : Algebra.adjoin k (Set.range ((↑) : s → K)) ≤ B := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = j₀
    · rw [hj]
      exact ⟨_, (hφ X).trans (aeval_X _)⟩
    · exact ⟨_, hC ⟨j, subset_adjoin _ _ ⟨j, hj, rfl⟩⟩⟩
  let ψ : RatFunc F →+* B := φ.codRestrict B fun x => ⟨x, rfl⟩
  have sur : Function.Surjective ψ := fun ⟨_, x, e⟩ => ⟨x, Subtype.ext e⟩
  haveI : Algebra.IsAlgebraic (RatFunc F) K := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (hs.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le le
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective ψ sur p
    refine ⟨q, fun z => hp (by rw [z, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, eval₂_map] at e
    exact e⟩
  exact ⟨F, inferInstance, inferInstance, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

end HilbertianFields.HilbertianProofs
