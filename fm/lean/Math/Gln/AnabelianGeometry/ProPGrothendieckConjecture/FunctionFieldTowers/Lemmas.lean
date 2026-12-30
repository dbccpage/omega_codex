import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem surface_group_torsion_free : SurfaceGroupTorsionFree₂ p Q a b := by
  intro h d hd
  by_contra hy
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hd
  exact (DeterminantFactorization.surfaceSubgroupFirstProperty_holds p Q ⟨h.2.1, Or.inl ⟨g, a, b, h.2.2⟩⟩ d hy).1 n hn e
end ProPGrothendieck
