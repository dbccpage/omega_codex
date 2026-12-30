import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Statement
import Gln.ForMathlib.Compatibility.ShortNames
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem radSt : RadSt := by
  intro ℓ K _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.2 inferInstance
  · refine ((tfae_universallyInjective (specMapOfRingHom₂ (algebraMap ℓ K))).out 1 2).2 ?_
    intro F _ g₁ g₂ h
    obtain ⟨a, rfl⟩ := Spec.map_surjective g₁
    obtain ⟨b, rfl⟩ := Spec.map_surjective g₂
    simp only [← Spec.map_comp] at h
    have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    exact congrArg Spec.map (CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap ℓ K F h'))
  · have : Subsingleton (Sp ℓ) := inferInstanceAs (Subsingleton (PrimeSpectrum ℓ))
    exact ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩

end EtaleCohomologyTheory
