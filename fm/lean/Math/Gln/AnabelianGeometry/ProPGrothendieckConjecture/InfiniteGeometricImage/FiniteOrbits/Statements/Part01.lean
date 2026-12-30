import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting

namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (u : MulAut Y.Q) (v : ℤ_[p]ˣ) (x y : Y.Q) (μ : Set Y.Q → ℚ_[p])
def DoubleCosetsMeeting (S : Set Y.Q) : Set Y.Q := (Cyc x : Set Y.Q) * S * (Cyc y : Set Y.Q)
def IsPowerScaling : Prop := HasMultiplier₂ u (v ^ 2) ∧ AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v (u x) ∧ AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y v (u y)
def IsIntersectionMeasure : Prop := (∀ S T, IsClopen S → IsClopen T → Disjoint S T → μ (S ∪ T) = μ S + μ T) ∧ (∀ (W : Subgroup Y.Q) g (n : ℕ), IsOpen (W : Set Y.Q) → x ^ n ∈ W → g * y ^ n * g⁻¹ ∈ W → μ (W * {g}) * n ^ 2 = I W (x ^ n) (g * y ^ n * g⁻¹)) ∧
  ∀ S, IsClopen S → μ ({x} * S) = μ S ∧ μ (S * {y}) = μ S ∧ (∀ u v, IsPowerScaling u v x y → μ (u '' S) = μ S) ∧ (DoubleCosetsMeeting x y S = S → ‖μ S‖ ≤ 1)
end
def IntersectionMeasureStatement : Prop := ForallSurfaceGroups fun _ _ Y => ∀ I (x y : Y.Q), U.IsIntersectionPairingFamily I → ∃ μ, IsIntersectionMeasure I x y μ
def F0 : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (u : MulAut Y.Q) q x, HasMultiplier₂ u q → ¬ IsOfFinOrder q → u x = x → x = 1
def ForallIntersectionMeasures (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), MulAut Y.Q → (_ _ : Y.Q) → (Set Y.Q → ℚ_[p]) → Prop) : Prop :=
  ForallSurfaceGroups fun p _ Y => ∀ I u v x y μ, U.IsIntersectionPairingFamily I → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ u → ¬ IsOfFinOrder v → IsPowerScaling u v x y → IsIntersectionMeasure I x y μ → T p Y u x y μ
def FewFixedPointsSmallMass : Prop := ForallIntersectionMeasures fun _ _ Y u x y _ => ∀ n ≠ (0 : ℕ), ∃ T : Finset Y.Q, ∀ g, (u ^ n) g ∈ DoubleCosetsMeeting x y {g} ↔ g ∈ DoubleCosetsMeeting x y T
def CellsAreClassesStatement : Prop := ForallIntersectionMeasures fun p _ _ u x y μ => ∀ S (n : ℕ), IsClopen S → DoubleCosetsMeeting x y S = S → u '' S = S → (∀ g ∈ S, (u ^ p ^ n) g ∉ DoubleCosetsMeeting x y {g}) → ‖μ S‖ ≤ (p : ℝ)⁻¹ ^ n
def AtomStatement₃ : Prop := ForallIntersectionMeasures fun p _ Y u x y μ => U.Og x y ∨ ∃ (g : _) (n : ℕ), (u ^ p ^ n) g ∈ DoubleCosetsMeeting x y {g} ∧ ∃ ε > 0, ∀ N : Subgroup Y.Q, IsOpenCharacteristicSubgroup N → ∃ V ≤ N, IsOpenCharacteristicSubgroup V ∧ ε ≤ ‖μ (DoubleCosetsMeeting x y (SetLike.coe V * {g}))‖
def FreePairHeisenbergQuotient : Prop := ForallSurfaceGroups fun p _ Y => ∀ a b : Y.Q, ¬ Commute a b → ∀ F, F = (Subgroup.closure {a, b}).topologicalClosure → ∃ α β γ : Y.Q → ℤ_[p], ContinuousOn α F ∧ ContinuousOn β F ∧ ContinuousOn γ F ∧
  (∀ g ∈ F, ∀ h ∈ F, α (g * h) = α g + α h ∧ β (g * h) = β g + β h ∧ γ (g * h) = γ g + γ h + α g * β h) ∧ α a = 1 ∧ α b = 0 ∧ β a = 0 ∧ β b = 1 ∧ γ a = 0 ∧ γ b = 0
def NoAtomAtOne : Prop := ForallIntersectionMeasures fun _ _ Y _ x y μ => ∀ ε > 0, ∃ N : Subgroup Y.Q, IsOpenCharacteristicSubgroup N ∧ ∀ V ≤ N, IsOpenCharacteristicSubgroup V → ‖μ (DoubleCosetsMeeting x y V)‖ < ε
def OfS : Prop := (F0 → FewFixedPointsSmallMass) ∧ (FewFixedPointsSmallMass → CellsAreClassesStatement → AtomStatement₃) ∧ (IntersectionMeasureStatement → F0 → FewFixedPointsSmallMass → CellsAreClassesStatement → FreePairHeisenbergQuotient → NoAtomAtOne)
end ProPGrothendieck.SO.FiniteOrbits₃
