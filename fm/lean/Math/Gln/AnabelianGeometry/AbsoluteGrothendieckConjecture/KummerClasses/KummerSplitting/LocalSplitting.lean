import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.KummerSplitting.KummerExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.KummerSplitting.Stabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.KummerSplitting.SplitPrimeCount
set_option autoImplicit false
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
open NumberField Polynomial IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem ncard_degree_one_primes_above_of_pow_mod {M : ℕ} (hM : 0 < M) {ζ : F} (hζ : IsPrimitiveRoot ζ M) {u b : 𝓞 F}
    (hu : u ≠ 0) (R : HeightOneSpectrum (𝓞 F)) (hMR : (M : 𝓞 F) ∉ R.asIdeal)
    (huR : u ∉ R.asIdeal) (hb : u - b ^ M ∈ R.asIdeal) :
    Module.finrank F (kummerSplittingField₂ F M (u : F)) ≤
      {Q : HeightOneSpectrum (𝓞 (kummerSplittingField₂ F M (u : F))) | Q.asIdeal.under (𝓞 F) = R.asIdeal ∧
        Ideal.absNorm Q.asIdeal = Ideal.absNorm R.asIdeal}.ncard := by
  have hu' : (u : F) ≠ 0 := fun h => hu (RingOfIntegers.ext h)
  have := isGalois_kummerSplittingField M (u : F) hM hu'
  obtain ⟨α, hα⟩ := exists_root_kummerSplittingField M (u : F) hM
  have hint : IsIntegral ℤ α := by
    apply IsIntegral.of_pow hM
    rw [hα]
    exact (RingOfIntegers.isIntegral_coe u).algebraMap
  let a : 𝓞 (kummerSplittingField₂ F M (u : F)) := ⟨α, hint⟩
  have ha : a ^ M = algebraMap (𝓞 F) (𝓞 (kummerSplittingField₂ F M (u : F))) u := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (kummerSplittingField₂ F M (u : F))) (kummerSplittingField₂ F M (u : F))
    rw [map_pow]
    show α ^ M = _
    rw [hα, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (kummerSplittingField₂ F M (u : F))) (kummerSplittingField₂ F M (u : F)),
      IsScalarTower.algebraMap_apply (𝓞 F) F (kummerSplittingField₂ F M (u : F))]
  let z : 𝓞 F := ⟨ζ, hζ.isIntegral hM⟩
  have hz : IsPrimitiveRoot z M :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 F) F) hζ
      (FaithfulSMul.algebraMap_injective _ _)
  have := R.isMaximal
  obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (R.asIdeal.primesOver (𝓞 (kummerSplittingField₂ F M (u : F)))))
  refine ncard_primes_above_of_trivial_stabilizer R.asIdeal R.ne_bot Q (fun σ hσ => kummerSplittingField_aut_eq_one_of_fix_root hζ hM hα σ ?_)
  have h1 := smul_root_eq_of_smul_prime_eq hM hz ha R.asIdeal hMR huR hb Q hQo.over.symm σ hσ
  exact congrArg Subtype.val h1

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerSplitting
