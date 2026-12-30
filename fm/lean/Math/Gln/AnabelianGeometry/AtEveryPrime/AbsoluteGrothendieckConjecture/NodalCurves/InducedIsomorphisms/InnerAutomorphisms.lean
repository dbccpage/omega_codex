import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InnerAutomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexGroups

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem center_eq_one_of_marked_proP_atEveryPrime {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hp : 2 ≤ p) (hP : ProP p F)
    (hM : MarkSys p α β x) {c : F} (hc : ∀ s : F, s * c = c * s) : c = 1 := by
  by_contra h1
  obtain ⟨h2, h3, -⟩ := ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM
  obtain ⟨z, hz, hcz⟩ := h2 c h1
  have h4 : ∀ s : F, s ∈ Cyc z := fun s => h3 z s c hz h1 hcz (by rwa [hc, mul_inv_cancel_right])
  exact Fn.markSys_not_commutative_atEveryPrime hp hP hM fun u v => as_comm hP (h4 u) (h4 v)

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
