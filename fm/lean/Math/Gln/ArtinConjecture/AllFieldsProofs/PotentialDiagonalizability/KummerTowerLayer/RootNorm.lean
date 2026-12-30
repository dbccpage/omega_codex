import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.TrinomialRootNorm.Ultrametric
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
variable {p : ℕ} [Fact p.Prime]

theorem rootNorm {N : ℕ} (hN : 2 ≤ N) {a c w w' : PadicAlgCl p} (ha : ‖a‖ ≤ 1)
    (hc : c ^ (p ^ N - 1) = (p : PadicAlgCl p))
    (hw : w ^ p ^ N = (p : PadicAlgCl p) * w + a) (hw' : w' ^ p ^ N = (p : PadicAlgCl p) * w' + a) :
    ‖w‖ ≤ 1 ∧ (w ≠ w' → ‖w - w'‖ = ‖c‖) ∧ ‖((w - w') / c) ^ p ^ N - (w - w') / c‖ < 1 :=
  ArtinAllFieldsProofs.UltrametricRootNormEstimate.rootNorm_gen Fact.out hN (ArtinAllFieldsProofs.UltrametricRootNormEstimate.norm_p_lt_one p) ha hc hw hw'

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
