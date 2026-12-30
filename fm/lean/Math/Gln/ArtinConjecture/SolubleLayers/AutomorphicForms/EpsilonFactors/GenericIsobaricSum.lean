import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.TwistHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SmallParameterRegular
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.Isomorphism
namespace ArtinSoluble.X.L7

theorem isobaricComponentGeneric_holds (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hC : WeilDeligneDictionary.Checks) (hR : ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.RegSmall) : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.IsobaricComponentGeneric := by
  refine fun a ε r hL F _ _ w => ⟨fun f h => ((hT.compF a ε r hL F f h).1 w).1, fun S hS m σ par => ?_⟩
  obtain ⟨⟨φ, h⟩, -⟩ := hT.comp a ε r hL F S hS.2
  obtain ⟨rfl, iso⟩ := (ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε r hL F S φ hS.2 h w).2 _ _ par
  exact ((hC a ε r hL).2 _ _ σ).2 (hR _ _ _ (ArtinGaloisProofs.a12.smallF_iso ((hT.small a ε r hL F S φ hS h).1 w) iso))

end ArtinSoluble.X.L7
