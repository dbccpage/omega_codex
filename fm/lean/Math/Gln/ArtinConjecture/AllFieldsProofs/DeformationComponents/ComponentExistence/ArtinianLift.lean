import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ArtinianLifting.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem kisinRingArtinianLifting : ST.kisinRingArtinianLifting (p := p) := by
  intro C w 𝒦 k P j h _ hP dict
  obtain ⟨hA, hj, hH⟩ := hP
  obtain ⟨E₀, fd₀, hL⟩ := LocalLiftingRing.largeEx p k P hA.1
  exact ⟨E₀, fd₀, fun E hE fd kr => ArtinAllFieldsProofs.ArtinianPointLifting.kisinRing_artLift hA hj hH dict fd
    (fun j' hj' a ha => hE (hL j' hj' a ha)) kr⟩

end ArtinAllFieldsProofs.CrystallinePath
