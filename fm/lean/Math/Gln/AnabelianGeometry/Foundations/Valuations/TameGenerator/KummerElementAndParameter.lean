import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.DiscretenessStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.NormalisedUniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatementsPrime

namespace PadicSections
namespace G

theorem kummer_inertiaMovesUniformizerRoots_of_hypotheses {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) (hR : FixesPlaceAndConstantsInInertia p ka E A)
    (hG : ParameterKummerAutExists p ka E A) (hU : PlaceUniqueOverRadicalField p ka E A) (hC : PlacesConjugateOverIntermediate p ka E A)
    (hUr : UniformizerStaysParameter p ka E A) : InertiaKummerActionOnRootsOfPrime p ka E A r := by
  intro hr hS hrp W hW t ht
  have hAC : IsAlgClosure E A := hS.2.2.2.2
  have : Algebra.IsAlgebraic E A := hAC.isAlgebraic
  have : IsAlgClosed A := hAC.isAlgClosed
  have hp : p.Prime := hS.1
  obtain ⟨u, hu, hul, hor⟩ := exists_isUniformizerAtPlace_valuation_lt_one W hW ht
  have hpar := hUr hS W hW u hu hul
  have hN5 := tameInertiaGenerator_of_place_unique_of_conjugate hS hR hG hU hC
  obtain ⟨τ, hτI, -, hτy⟩ := (hN5 W hW).1 ∅ (algebraMap E A u)
    (IntermediateField.algebraMap_mem _ u) hul hpar
  have hpos : ∀ N : ℕ, r ^ N ≠ 0 := fun N => pow_ne_zero _ hr.ne_zero
  have hex : ∀ N : ℕ, ∃ z : A, z ^ (r ^ N) = algebraMap E A t := fun N =>
    IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero (hpos N))
  let s : ℕ → A := fun N => Classical.choose (hex N)
  have hs : ∀ N, s N ^ (r ^ N) = algebraMap E A t := fun N => Classical.choose_spec (hex N)
  have hta : algebraMap E A t ≠ 0 := by simpa using ht.1
  have hs0 : ∀ N, s N ≠ 0 := by
    intro N h
    have := hs N
    rw [h, zero_pow (hpos N)] at this
    exact hta this.symm
  have hN1 : ∀ N : ℕ, 1 ≤ r ^ N := fun N => Nat.one_le_iff_ne_zero.mpr (hpos N)
  have hNp : ∀ N : ℕ, ¬ p ∣ r ^ N := by
    intro N hd
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd)).symm
  refine ⟨τ, s, fun N => τ (s N) / s N, hτI, fun N => ⟨hs N, ?_, ?_⟩⟩
  · rcases hor with rfl | rfl
    · exact hτy (r ^ N) (hN1 N) (hNp N) (s N) (hs N)
    · have hy : (s N)⁻¹ ^ (r ^ N) = algebraMap E A t⁻¹ := by
        rw [inv_pow, hs N, map_inv₀]
      have h1 := (hτy (r ^ N) (hN1 N) (hNp N) _ hy).inv
      rwa [map_inv₀, inv_div_inv, inv_div] at h1
  · exact (div_mul_cancel₀ _ (hs0 N)).symm

theorem t_of_parts {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (hUn : ClosurePlaceHasUniformizer p ka E A)
    (hUr : UniformizerStaysParameter p ka E A) (hF : ParameterAfterFiniteAdjoin p ka E A) : ParameterExistsOverConstants p E A := by
  intro W hW s
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  obtain ⟨t, ht⟩ := hUn hS W hW
  obtain ⟨u, hu, hul, -⟩ := exists_isUniformizerAtPlace_valuation_lt_one W hW ht
  exact hF hS W hW s (algebraMap E A u) (IntermediateField.algebraMap_mem _ u) hul
    (hUr hS W hW u hu hul)

end G
end PadicSections
