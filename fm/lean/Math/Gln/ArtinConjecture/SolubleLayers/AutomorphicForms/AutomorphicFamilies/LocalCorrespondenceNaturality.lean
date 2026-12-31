import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.ConductorSteps
namespace ArtinSoluble.X.Fr
open ArtinGalois.EllipticWhittakerLocal
theorem ellipticParameterPrimeRank_of (llc : LocalCorrespondence.LLC) (hb : EllipticEpsilonConductor) (hc : EllipticUnramifiedSelfTwist) (hd : WeilDeligneClifford) (he : InducingCharacterRegular) (hsc : EllipticLevelIsSupercuspidal) : EllipticParameterPrimeRank := by
  obtain ⟨hA, hS, -, -, -, -, hN⟩ := llc
  intro a ε r hL x n e σ hp ho hE
  obtain ⟨-, ϖ, -, -, -, hU, -⟩ := id hE
  have h1 : 1 ≤ n := hp.one_lt.le
  obtain ⟨y, j, χ, hdeg, hq, hϖ, hind⟩ := hd a ε r hL hA hS x n σ ϖ hp (hsc x n e σ h1 hE) hU (hc x n e σ ϖ h1 hE hU)
  exact ⟨y, j, χ, ϖ, hdeg, hU, hϖ, hind, he a ε r hL hA hS (hN a ε r hL).2 x y n e σ j χ ϖ hp ho hE hdeg hq hU hϖ hind⟩
end ArtinSoluble.X.Fr
