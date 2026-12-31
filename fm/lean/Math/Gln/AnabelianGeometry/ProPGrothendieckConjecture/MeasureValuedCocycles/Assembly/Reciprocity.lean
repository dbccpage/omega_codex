import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.NontrivialCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.LipschitzWeight
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.CharacterOnIdeals
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.SplitPrimes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclicCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Units.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Units.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Units.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.AuxiliaryCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.UnramifiedCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.Main

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem holdsFE : FrobeniusElementProperties := frobeniusExistence_holds
theorem holdsNF : NormFrobeniusCompatibility := normFrobeniusCompatibility_of holdsFE
theorem dedekind_zeta_pole_estimate_holds : DedekindZetaPoleEstimate := dedekind_zeta_pole_estimate
theorem euler_product_estimate_holds : EulerProductEstimate := euler_product_estimate_of_dedekind_zeta_pole dedekind_zeta_pole_estimate_holds
theorem zeta_estimate_three_holds : IdealSetExtensionLemma := conclusion_of_zetaEstimate euler_product_estimate_holds dedekind_zeta_pole_estimate_holds
theorem holdsWF : WeightFunctionExistence := weightFunctionExistence_holds
theorem zeta_estimate_two_holds : ExistsNonnegWeightOnIntegers := zeta_estimate_two_of_lemmas holdsWF
theorem character_on_ideals_holds : NontrivialRayCharacterEstimate := character_on_ideals_of_lemmas zeta_estimate_two_holds dedekind_zeta_pole_estimate_holds
theorem zeta_estimate_four_holds : FiniteAbelianIdealExtensionLemma := zeta_estimate_four_of_lemmas character_on_ideals_holds euler_product_estimate_holds dedekind_zeta_pole_estimate_holds zeta_estimate_three_holds
theorem frobenius_generation_holds : FrobeniusGeneration := frobenius_generation_of_lemmas euler_product_estimate_holds dedekind_zeta_pole_estimate_holds zeta_estimate_three_holds
theorem cyclotomic_frobenius_holds : TotallyComplexAbelianGroupLemma := cyclotomic_frobenius_of_frobenius_elements holdsFE
theorem artin_map_kernel_holds : ArtinMapKernel := artin_map_kernel_of_lemmas holdsFE holdsNF cyclotomic_frobenius_holds zeta_estimate_four_holds frobenius_generation_holds
theorem herbrand_quotient_torsion_holds : HerbrandQuotientTorsion := herbrand_quotient_torsion
theorem herbrand_quotient_units_holds : HerbrandQuotientUnits := herbrand_quotient_units_of_torsion herbrand_quotient_torsion_holds
theorem ambiguous_classes_holds : AmbiguousClasses := ambiguous_classes_of_herbrand_quotient_units herbrand_quotient_units_holds
theorem auxiliary_character_holds : AuxiliaryCharacterLemma := auxiliary_character
theorem reciprocity_lemma_one_holds : GaloisSubgroupPrimeLemma := reciprocity_lemma_one
theorem reciprocity_unramified_case_holds : UnramifiedTotallyComplex := reciprocity_unramified_case_of_lemmas ambiguous_classes_holds auxiliary_character_holds artin_map_kernel_holds holdsNF frobenius_generation_holds holdsFE
theorem holdsRC : ReciprocityWithLocalComponents := thRC reciprocity_unramified_case_holds reciprocity_lemma_one_holds holdsNF holdsFE

open scoped Pointwise in
theorem memberRC (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
    (_ : IsTotallyComplex K) (r : ℕ) (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod (p ^ r))) (d : Ideal (𝓞 K) → Multiplicative (ZMod (p ^ r))),
      ψ ≠ 1 ∧ IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ Fd p ψ d ∧ ∃ M : ℕ, ∀ ν : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {ν}) → (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
        MulAction.stabilizer (Ω ≃ₐ[K] Ω) w ≤ ψ.ker ∨ ν - 1 ∈ w.comap (algebraMap (𝓞 K) (𝓞 Ω)) ^ M) → om d (Ideal.span {ν}) = 1 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := CyclotomicField.isCyclotomicExtension 3 ℚ
  have : IsTotallyComplex (CyclotomicField 3 ℚ) := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) _ (by norm_num)
  obtain ⟨r, ψ, d, h1, h3, h4⟩ := exists_ne_one_character_agreesOnFrobenius p h2 (CyclotomicField 3 ℚ) (AlgebraicClosure (CyclotomicField 3 ℚ))
  exact ⟨_, _, _, inferInstance, _, _, inferInstance, this, r, ψ, d, h1, h3, h4, holdsRC p _ _ r ψ d h3 h4⟩
end ProPGrothendieck.MeasureValuedCocycles
