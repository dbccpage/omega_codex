import Mathlib

namespace PadicSections
namespace G

theorem exists_finite_extension_ringHom_over_fractionField {A R K : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [hR : Algebra.FiniteType A R] (h : ∀ s : A, s ≠ 0 → algebraMap A R s ≠ 0) :
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁), FiniteDimensional K K₁ ∧
      ∃ g : R →+* K₁, ∀ a : A, g (algebraMap A R a) = algebraMap K K₁ (algebraMap A K a) := by
  classical
  set M := Algebra.algebraMapSubmonoid R (nonZeroDivisors A)
  let Rl := Localization M
  have hne : algebraMap R Rl 1 ≠ 0 := by
    intro h1
    obtain ⟨⟨x, hx⟩, hx0⟩ := (IsLocalization.map_eq_zero_iff M Rl 1).1 h1
    obtain ⟨s, hs, rfl⟩ := hx
    exact h s (nonZeroDivisors.ne_zero hs) (by simpa using hx0)
  have : Nontrivial Rl := ⟨⟨_, _, hne⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Rl
  let K₁ := Rl ⧸ m
  letI : Field K₁ := Ideal.Quotient.field m
  have : IsLocalization (Submonoid.map (algebraMap A R) (nonZeroDivisors A)) Rl :=
    Localization.isLocalization
  let f1 : K →+* Rl := IsLocalization.map (M := nonZeroDivisors A) (S := K) Rl (algebraMap A R)
    (T := Submonoid.map (algebraMap A R) (nonZeroDivisors A)) (Submonoid.le_comap_map _)
  have hf1 : f1.FiniteType := by
    have hf : (algebraMap A R).FiniteType := RingHom.finiteType_algebraMap.2 hR
    exact RingHom.finiteType_localizationPreserves (algebraMap A R) (nonZeroDivisors A) K Rl hf
  let e : K →+* K₁ := (Ideal.Quotient.mk m).comp f1
  letI : Algebra K K₁ := e.toAlgebra
  have he : e.FiniteType := hf1.comp_surjective Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K K₁ := RingHom.finiteType_algebraMap.1 he
  refine ⟨K₁, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing K K₁,
    (Ideal.Quotient.mk m).comp (algebraMap R Rl), fun a => ?_⟩
  change Ideal.Quotient.mk m (algebraMap R Rl (algebraMap A R a)) =
    Ideal.Quotient.mk m (f1 (algebraMap A K a))
  congr 1
  exact (IsLocalization.map_eq (S := K) (Q := Rl) (M := nonZeroDivisors A) (g := algebraMap A R)
    (T := Submonoid.map (algebraMap A R) (nonZeroDivisors A)) (Submonoid.le_comap_map _) a).symm

end G
end PadicSections
