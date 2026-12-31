import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k n k' n' : ℕ}

theorem flagsCorrespond_unique_atEveryPrime [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] (hp : 2 ≤ p) (hP : ProP p F')
    {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {x' : Fin n' → F'} (hS : G'.Str p x') (hR : G'.Rig) {φ : F ≃* F'}
    {b : GraphFlag k n} {b₁ b₂ : GraphFlag k' n'} (h1 : flagsCorrespond G G' φ b b₁) (h2 : flagsCorrespond G G' φ b b₂) : b₁ = b₂ := by
  obtain ⟨g, hg, e1⟩ := h1
  obtain ⟨g', hg', e2⟩ := h2
  obtain ⟨hv, hs⟩ := mapsOntoConjugate_vertex_unique hR hg' hg
  refine flag_eq_of_conj_in_vertex_group_atEveryPrime hp hP hS hv hs ?_
  rw [← cyc_conj_eq_cyc_conj _ e1, ← e2]
  congr 1
  group

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
