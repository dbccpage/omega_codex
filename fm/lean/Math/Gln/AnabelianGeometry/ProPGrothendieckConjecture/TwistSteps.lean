import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def SolutionsMoveAlongTwist : Prop := ∀ (T : BranchedGaloisCover k Q) σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → (∃ σ' : k ≃+* k, ⇑σ' = σ) ∧
  ∀ n K1, T.Sol n K1 → ∃ K2, T.Sol n K2 ∧ ∀ z, τ z ∈ K2 ↔ z ∈ K1

end ProPGrothendieck
