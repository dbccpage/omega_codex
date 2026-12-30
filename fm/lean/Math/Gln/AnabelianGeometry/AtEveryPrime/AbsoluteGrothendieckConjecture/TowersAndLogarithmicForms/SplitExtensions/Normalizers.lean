import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Normalizers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* G1)
variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace pr.ker]

theorem mem_cyc_of_conj_mem_cyc_atEveryPrime (hp : 2 ≤ p) (hP : ProP p pr.ker) {n : ℕ} {α β : Fin 0 → pr.ker} {x : Fin n → pr.ker}
    (hM : MarkSys p α β x) (c : Fin n) {k z : pr.ker} (hz : z ∈ Cyc (x c)) (hz1 : z ≠ 1)
    (hk : k * z * k⁻¹ ∈ Cyc (x c)) : k ∈ Cyc (x c) :=
  (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_malnormal₂_atEveryPrime p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hP hM c c k z hz1 hz hk).2

end

end

end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
