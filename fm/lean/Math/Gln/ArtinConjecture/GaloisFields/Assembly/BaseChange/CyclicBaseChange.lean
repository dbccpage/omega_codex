import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.SupercuspidalityMultiplicity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.EllipticPrimeRank.ellipticSupercuspidalAllRanks_holds : ArtinGalois.EllipticPrimeRank.EllipticSupercuspidalAllRanks := by
  unfold ArtinGalois.EllipticPrimeRank.EllipticSupercuspidalAllRanks
  intro n _ x e σ h
  exact ArtinGaloisProofs.EllipticImpliesSupercuspidal.main σ e h

theorem ArtinGalois.EllipticPrimeRank.e1J_holds : ArtinGalois.EllipticPrimeRank.E1J := by
  unfold ArtinGalois.EllipticPrimeRank.E1J
  intro hsc hmc
  unfold ArtinGalois.EllipticPrimeRank.E1
  intro n hn x
  obtain ⟨c, C, hc, hC, hm, hk⟩ := hmc n hn x
  exact ⟨c, C, hc, hC, fun e σ hσ => ⟨hsc n hn x e σ hσ, hm e σ hσ⟩, hk⟩
