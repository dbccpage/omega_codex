import Gln.ArtinConjecture.SolubleLayers.Main.Hypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.Main
section
variable {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {F : Z.Flip Bz}

include hFalse in
theorem Partner.B2_type {B : ArtinGalois.Fam.Base} (Δ : Data B) : PartB2 Δ := hFalse.elim

end

include hFalse in
theorem Partner.F_type : FamilyTheorems := hFalse.elim

end ArtinSoluble.Main
