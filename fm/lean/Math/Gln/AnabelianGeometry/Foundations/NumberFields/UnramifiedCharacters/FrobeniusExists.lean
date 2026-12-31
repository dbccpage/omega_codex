import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PlaceOverPrime
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.FrobeniusAtPlace
import Gln.AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.FrobeniusInertia

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

theorem frobenius_exists_holds : FixedFieldPrimesAndOrbits := by
  intro W _ hW
  refine ⟨fun u hu => ⟨RealQuadraticModularity.pu_isMaximal W u hu, RealQuadraticModularity.exists_frobenius_mem_at_place W hW u hu⟩,
    fun 𝔮 h𝔮 => RealQuadraticModularity.exists_place_over_maximal_ideal₂ W 𝔮 h𝔮, fun u u' hu hu' => ⟨fun h => ?_, ?_⟩⟩
  · exact RealQuadraticModularity.exists_act_eq_of_pu_eq W hW u u' hu hu' h
  · rintro ⟨g, hg, rfl⟩
    exact (RealQuadraticModularity.pu_act_eq_of_mem W hg u).symm

end CharactersAndValuations
end G
end PadicSections
