import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.HeckeComponents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ThetaInfinitesimalCharacter
theorem ArtinSoluble.X.Fr.theta_components_weight_of (th : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU) : ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness.ComponentWeightMatches := fun a b c d k _ _ k' L K _ _ hS T gc bf g n O n1 =>
  (infExact th a b c d k k' L K hS T gc bf g n O n1).imp fun _ H κ le Tw eN S t ok i _ _ _ h j _ τ => NonzeroMembersCuspidalSameSpace.part_inf h (H κ le Tw eN S t ok i τ) j
