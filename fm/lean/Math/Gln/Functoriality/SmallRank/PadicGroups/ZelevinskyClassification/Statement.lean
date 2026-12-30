import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AutomorphicRepresentationsGL WeilDeligneTheory SymplecticTransfer
def Comm : Prop := ∀ (x : Pt) (n : ℕ) (β β' : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (π' : ∀ i, Rp (GLv (β'.B i) x.v)) Δ
  (s : Fin β.r ≃ Fin β'.r), IsSegmentQuotientFamily β π Δ → (∀ i j, ¬ (Δ i).Linked (Δ j)) → IsBlockPermutation π π' s → AutomorphicRepresentationsGL.Lc.EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β' π' 0)
end LocalHarmonicAnalysis.ClassTwistDual
