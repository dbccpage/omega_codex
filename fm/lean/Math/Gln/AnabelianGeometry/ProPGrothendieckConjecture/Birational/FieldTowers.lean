import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups

noncomputable section
namespace ProPGrothendieck.Birational₂
def IsGaloisOrFiniteTower (k : Type) [Field k] : ℕ → ∀ (K : Type) [Field K], Prop
  | 0 => fun K _ => ∃ _ : Algebra k K, FiniteDimensional k K
  | n + 1 => fun K _ => ∃ (M : Type) (_ : Field M) (_ : Algebra M K), (IsGalois M K ∨ FiniteDimensional M K) ∧ IsGaloisOrFiniteTower k n M
structure Fd where
  (L Ω : Type)
  [l : Field L] [c : CharZero L] [o : Field Ω] [a : Algebra L Ω] [k : IsAlgClosed Ω]
  F : IntermediateField L Ω
  [g : Algebra.IsAlgebraic F Ω]
  fg : F.FG
  tr : Algebra.trdeg L F ≠ 0
attribute [instance] Fd.l Fd.c Fd.o Fd.a Fd.k Fd.g
abbrev Fd.G (X : Fd) := X.Ω ≃ₐ[X.F] X.Ω
def Fd.d (X : Fd) := Algebra.trdeg X.L X.F
section
variable {X Y : Fd} (α : X.G ≃ₜ* Y.G)
def IsInducedByUniqueFieldIso : Prop := ∃! θ : X.Ω ≃+* Y.Ω, (∀ x, θ x ∈ Y.F ↔ x ∈ X.F) ∧ ∀ g x, θ (g x) = α g (θ x)
def PreservesGeometricSubgroup : Prop := ∀ g, α g ∈ Ge Y.F ↔ g ∈ Ge X.F
end
def HaveTowerConstantFields (p : ℕ) [Fact p.Prime] (n : ℕ) (X Y : Fd) : Prop := ¬ IsAlgClosed X.L ∧ ¬ IsAlgClosed Y.L ∧
  (IsGaloisOrFiniteTower ℚ n X.L ∧ IsGaloisOrFiniteTower ℚ n Y.L ∨ IsGaloisOrFiniteTower ℚ_[p] n X.L ∧ IsGaloisOrFiniteTower ℚ_[p] n Y.L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 X.L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L)
def BirationalGrothendieckOverTowers (n : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (X Y : Fd) (α : X.G ≃ₜ* Y.G), p ≠ 2 → HaveTowerConstantFields p n X Y → IsInducedByUniqueFieldIso α
def DK : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : Fd) (α : X.G ≃ₜ* Y.G), HaveTowerConstantFields p n X Y → PreservesGeometricSubgroup α ∧ X.d = Y.d
def FinitelyGeneratedGaloisTower : Prop := ∀ (p n : ℕ) [Fact p.Prime] (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (T : Finset (Ω ≃ₐ[L] Ω)),
  (Subgroup.closure (T : Set (Ω ≃ₐ[L] Ω))).topologicalClosure = ⊤ → ¬ IsAlgClosed L → ¬ IsGaloisOrFiniteTower ℚ n L ∧ (IsGaloisOrFiniteTower ℚ_[p] n L → IsGaloisOrFiniteTower ℚ_[p] 0 L)
def B1 : Prop := ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (X Y : Fd) (α : X.G ≃ₜ* Y.G), p ≠ 2 → q ≠ 2 → HyperbolicCurves.IsGaloisOverSubPadic p X.L → HyperbolicCurves.IsGaloisOverSubPadic q Y.L → HyperbolicCurves.MissesAlgebraicNumber X.L → HyperbolicCurves.MissesAlgebraicNumber Y.L →
  X.d = 1 → Y.d = 1 → PreservesGeometricSubgroup α → IsInducedByUniqueFieldIso α
def TowerExamplesInEveryDimension : Prop := ∀ (p d : ℕ) [Fact p.Prime], ∃ X Y : Fd, HaveTowerConstantFields p 1 X X ∧ HaveTowerConstantFields p 1 Y Y ∧ IsGaloisOrFiniteTower ℚ 1 X.L ∧ IsGaloisOrFiniteTower ℚ_[p] 1 Y.L ∧ X.d = d + 1 ∧ Y.d = d + 1 ∧ HyperbolicCurves.IsGaloisOverSubPadic p X.L ∧ HyperbolicCurves.MissesAlgebraicNumber X.L ∧
  ∀ n, (∃ z : X.L, IsPrimitiveRoot z (p ^ n)) ∧ ∃ z : Y.L, IsPrimitiveRoot z (p ^ n)
end ProPGrothendieck.Birational₂
