import Gln.Functoriality.Icosahedral.AdmissibleExactness
import Gln.Functoriality.Icosahedral.InfinitePlaces.GammaFactor
import Gln.Functoriality.Icosahedral.InfinitePlaces.GammaSeparation
import Gln.Functoriality.Icosahedral.InfinitePlaces.BrauerInduction
import Gln.Functoriality.Icosahedral.InfinitePlaces.InducedCharacter
import Gln.Functoriality.Icosahedral.InfinitePlaces.EulerFactors
import Gln.Functoriality.Icosahedral.InfinitePlaces.ArtinComponents
namespace IcosahedralArtin.ArtinArchimedeanExactness
theorem artinExactAtInfinity_all : ArtinInfiniteComponents := infArt (gx (gLoc w5)) w5 brG mackey_inducedCharacterValues artEul
end IcosahedralArtin.ArtinArchimedeanExactness
namespace IcosahedralArtin.B
theorem exactnessAtInfinitePlaces₂ : ExactnessAtInfinitePlaces := by
  intro _ _ F _ N ρ π hF hM _
  obtain ⟨h1, h2⟩ := IcosahedralArtin.ArtinArchimedeanExactness.artinExactAtInfinity_all F N ρ {π} hF hM
  refine ⟨fun w c hc => ?_, fun w => ?_⟩
  · obtain ⟨a, b, e1, e2, e3⟩ := h1 w c hc
    exact ⟨a, b, e1, e2, (Multiset.singleton_bind _ _).symm.trans e3⟩
  · exact (Multiset.singleton_bind _ _).symm.trans (h2 w)
end IcosahedralArtin.B
