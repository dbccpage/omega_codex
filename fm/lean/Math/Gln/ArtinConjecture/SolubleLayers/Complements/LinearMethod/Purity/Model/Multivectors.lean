import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.MultivectorExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Main
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Purity₂.Mod
open Fam Multivectors
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

variable [IsIso D.B]

theorem hasMultivector_values (C : Type) [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] (𝔰 : Source D.B) :
    HasMultivector₂ C (𝔰.values D.basic) (Setup.of 𝔰 D.κ_pos).locals := fun _ _ le _ _ _ _ one b =>
  one.nonempty_multivector 𝔰 D.κ_pos (hasMu le) ((isFix_branchCharacter D b).res le) fun _ => Fam.Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b _)

open TowerClassicalPoints in
theorem hasMultivector_values_ultra (𝔰 : Source D.B) : HasMultivector₂ (Ultra ℂ_[p]) (𝔰.values D.basic) (Setup.of 𝔰 D.κ_pos).locals := hasMultivector_values _ 𝔰

end ArtinSoluble.L.Purity₂.Mod
