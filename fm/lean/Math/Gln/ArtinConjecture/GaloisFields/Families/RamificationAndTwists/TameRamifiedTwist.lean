import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.TwistReadingStatements
import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.RamifiedLocalParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical

theorem ArtinGaloisProofs.TwistedEulerDegrees.twistDegreePosOfRamified_holds : ArtinGaloisProofs.TwistedEulerDegrees.TwistDegreePosOfRamified := by
  unfold ArtinGaloisProofs.TwistedEulerDegrees.TwistDegreePosOfRamified
  intro _ hF _ B Δ D₀ 𝓦 hW i' i h n C τ _ k _ Y _ _ _ j β _ _ _ hDCl z _ _ hz w w' hA hU H hH
  obtain ⟨-, g, hg, v, w₀, hzv, hl, hnu⟩ := ((hW.lk i k j).2.ram z).1 hz
  obtain rfl := hU g hg v w₀ hzv hl
  have hcu : ArtinGalois.Fam.IsAlmostSphericalCuspForm (hW.lk i k j).1.φ := by
    obtain ⟨f0, hf0, -⟩ := (hW.lk i k j).1.𝓕.hx0.1.2
    obtain ⟨n0, hn0, -⟩ := hf0.exists
    beta_reduce at hn0
    have hc := ArtinGaloisProofs.F8_blocks.cuspidal_of_isForm₂ hn0
    exact hc
  exact ArtinGaloisProofs.RamifiedTwistDegree.loc (K' := (hW.D i').K) (Fact.out : B.p.Prime).pos hF.ins.llc hcu
    (hDCl w₀ w' hA.1 hA.2.1 hA.2.2).1 hnu H hH
