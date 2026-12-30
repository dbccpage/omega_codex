import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def alternatingMatrixNormalForm : Prop := ∀ (h : ℕ) (c : Fin h → Fin h → ZMod p), (∀ i, c i i = 0) →
    (∀ i j, c i j = - c j i) →
    (∀ a : Fin h → ZMod p, (∀ j, ∑ i, a i * c i j = 0) → a = 0) →
    ∃ (g : ℕ) (A B : Fin g → Fin h → ZMod p), g + g = h ∧
      ∀ i j, c i j = ∑ k, (A k i * B k j - B k i * A k j)

def a3_DetP : Prop := ∀ (G : Type) [Group G] [Finite G] (ι : Type) [Fintype ι] [LinearOrder ι]
    (x : ι → G), Subgroup.closure (Set.range x) = ⊤ →
    ∀ (l : ι → G → ZMod p), (∀ i a b, l i (a * b) = l i a + l i b) →
    (∀ i j, l i (x j) = if i = j then 1 else 0) →
    ∀ (T : ι → ι → G → ZMod p), (∀ i j a b, T i j (a * b) = T i j a + T i j b + l i a * l j b) →
    ∀ (z : G), z ∈ commutator G → (∀ i j, T i j z = 0) →
    z ∈ ⁅lam p G 1, (⊤ : Subgroup G)⁆

def a3_AbP : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ι : Type) [Fintype ι] (x : ι → V),
    a3_Free p x → ∀ (w : V), (∀ l, IsHom p (⊤ : Subgroup V) l → l w = 0) →
    ∀ (A : Type) [CommGroup A] [Finite A], IsPGroup p A → ∀ (f : V →* A),
    IsLocallyConstant f → f w = 1

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
