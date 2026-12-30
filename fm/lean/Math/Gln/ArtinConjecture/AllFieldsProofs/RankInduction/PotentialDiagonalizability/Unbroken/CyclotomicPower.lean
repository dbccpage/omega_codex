import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def epsPow (k : ℕ) : Γ p → (Qp p)ˣ := fun g => (Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (ArtinAllFields.EF.EveryFieldAutomorphy.epsL g)) ^ k
end ArtinAllFieldsProofs.PotentialDiagonalisability
