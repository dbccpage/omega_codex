import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Comparison

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelComparisonAssembly
end AbsoluteGrothendieck.ClosedGroupLevels.LevelComparisonAssembly
namespace AbsoluteGrothendieck.ClosedGroupLevels.Chain
end AbsoluteGrothendieck.ClosedGroupLevels.Chain
namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (F1 G cb cu ed g1 i1 i2 i3 i4 i5 i6)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (k mk n1 pre q tb vt y α1 β1)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelComparisonAssembly
variable (p : ℕ) [Fact p.Prime]

theorem as_cmp (hD : InvertedEdgeVanishes p) (hI : Id_Cut p) (hK : VertexOverVertexKernels p) (hC : LevelChains p) : TreeComparison p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH N N' _ _ h1 h2 h3
  obtain ⟨-, -, d3⟩ := hD hp Γ E π g n α β x hH N N' h1 h2 h3
  obtain ⟨i1, i2, i3, i4, -⟩ := hI hp Γ E π g n α β x hH N N' h1 h2 h3
  obtain ⟨c1, c2⟩ := hC hp Γ E π g n α β x hH N N' h1 h2 h3
  refine ⟨i1, fun C hC' => i2 C (Or.inl hC'), d3, c1, fun V hV => ⟨i3 V hV, fun V' hV' e => ?_, c2 V hV⟩⟩
  subst e
  obtain ⟨k1, k2⟩ := hK hp Γ E π g n α β x hH N N' h1 h2 h3 V' hV' hV
  exact ⟨(i4 V' hV' hV).1, k1, k2⟩

end AbsoluteGrothendieck.ClosedGroupLevels.LevelComparisonAssembly
