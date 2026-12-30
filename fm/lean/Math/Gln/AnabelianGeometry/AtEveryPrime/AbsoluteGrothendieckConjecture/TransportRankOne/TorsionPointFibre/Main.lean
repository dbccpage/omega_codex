import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightVectorBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightMinusOne
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.WeightMinusTwo

namespace AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem torsionFibreMatrixImplication_holds_atEveryPrime : TorsionFibreReductionAtEveryPrime p := by
  intro _ _ hp d e R act c up U T hB ζ hζ
  obtain ⟨H0, v, w, hH0, hv⟩ := exists_fibre_basis_weight_vectors_atEveryPrime hp act c up U T hB ζ hζ
  refine ⟨⟨H0, v, w, hH0, hv⟩, fun H m E cc hH hinj hTE hcol => ⟨fun v0 h0 => ?_, fun Ω hΩ => ?_⟩⟩
  · exact mem_range_of_weight_neg_one_atEveryPrime U ζ v w hp H H0 hH hH0 _ (fun l => (hv l).1) (fun l => (hv l).2.1)
      (fun l => (hv l).2.2) E cc hTE hcol v0 h0
  · exact matrix_eq_zero_of_weight_neg_two_atEveryPrime U ζ v w hp H H0 hH hH0 _ (fun l => (hv l).2.1) (fun l => (hv l).2.2) E cc hinj hTE
      hcol Ω hΩ

end AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
