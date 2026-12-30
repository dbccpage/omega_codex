import Gln.ArtinConjecture.SolubleLayers.Main.AxisData
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.Gluing
namespace ArtinSoluble.X.Fr
open ArtinGalois.BNodes2 ArtinGalois.BNodes6

theorem partB2 {B : ArtinGalois.Fam.Base} (Δ : Main.Data B) : Main.PartB2 Δ :=
  ⟨totallyComplexNotCMClaims_holds _, splitUnramifiedFieldClaims_holds _ _, dihedralStepTotallyRealClaims_holds _ _ _ _ _ _ Δ.d6, twoStepTowerUnramifiedClaims_holds _ _ _ _ _ _ _ Δ.d7, ArtinGalois.BNodes.seed_holds ArtinGalois.Data.b1_1_holds _ _ _ _ _ _ _ _ Δ.d8,
    ⟨i9Even_holds _ _ _ _ _ _ _ _ _ Δ.d9, i9Onto_holds _ _ _ _ _ _ _ _ _ Δ.d9, i9Mono_holds _ _ _ _ _ _ _ _ _ Δ.d9⟩,
    ArtinGalois.AutomorphyLiftingGlobalData.limitPrimeGoodness_holds _ _ _ _ _ _ _ _ _ _ _ Δ.d11, globalDataAuxiliaryProperty_holds _ _ _ _ _ _ _ _ _ _ Δ.d10, PropB2_4_holds _ _ _ _ _ _ _ _ _ _ Δ.d10⟩

end ArtinSoluble.X.Fr
