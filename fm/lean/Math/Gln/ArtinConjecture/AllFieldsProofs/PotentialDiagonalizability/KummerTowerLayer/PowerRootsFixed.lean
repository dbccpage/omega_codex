import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.PowerRootAction.Main
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem powFix (L : PField p) (hmu : ∀ s ∈ L.fixingSubgroup, (p : ℤ_[p]) ∣ epsL s - 1)
    (r : ℕ → PadicAlgCl p) (hr0 : r 0 ∈ L) (hr : ∀ n, r (n + 1) ^ p = r n)
    (g : PadicAbsoluteGaloisGroup₂ p) (hg : g ∈ L.fixingSubgroup) (n : ℕ) : (g ^ p ^ (2 * n)) (r n) = r n :=
  ArtinAllFieldsProofs.KummerRootPowerFixed.powFix L hmu r hr0 hr g hg n

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
