import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.CoveringOfThricePuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
def ConstantFixingEndomorphisms (T : Type) [Field T] : Submonoid (T →+* T) := ⟨⟨{μ | FixesAlgebraicNumbers μ}, fun a b z h => (congrArg _ (b z h)).trans (a z h)⟩, fun _ _ => rfl⟩
abbrev Bd.A (X : Bd) := X.Ω ≃ₐ[X.kb] X.Ω
def HoldsNearIdentity₂ (X : Bd) (R : X.P → Prop) : Prop := ∃ S : Finset X.T, ∀ g : X.P, (∀ x ∈ S, g x = x) → R g
def W0 : Prop := ∀ X : Bd, IsGalois X.F X.T ∧ (∀ z : X.Ω, (IsAlgebraic ℤ z ↔ z ∈ X.kb) ∧ (IsAlgebraic ℤ z → z ∈ X.T)) ∧ Countable X.Ω ∧ ∀ μ : ConstantFixingEndomorphisms X.T, (∃ φ : X.A, ∀ z : X.T, φ z = μ.1 z) ∧
  ∃ (U : OpenSubgroup X.P) (r : U →* X.P), Continuous r ∧ IsOpenMap r ∧ ∀ g z, μ.1 (r g z) = g.1 (μ.1 z)
def P5 : Prop := ∀ (X Y : Bd) (τ : X.kb ≃+* Y.kb) (U : OpenSubgroup X.P) (r : U →* Y.P), Y.HasOddPrimeBaseCondition → Continuous r → IsOpen (r.range : Set Y.P) →
  (∀ (g : U) (a b : X.kb) (x : X.T) (y : Y.T), (x : X.Ω) = a → (y : Y.Ω) = τ a → (g.1 x : X.Ω) = b → (r g y : Y.Ω) = τ b) →
  ∃ θ : Y.T →+* X.T, (∀ (a : X.kb) (y : Y.T), (y : Y.Ω) = τ a → (θ y : X.Ω) = a) ∧ ∀ g y, θ (r g y) = g.1 (θ y)
def Z1 : Prop := ∀ (X : Bd) (μ ν : ConstantFixingEndomorphisms X.T), X.HasOddPrimeBaseCondition → (HoldsNearIdentity₂ X fun g => FixesAlgebraicNumbers g → ∃ h : X.P, ∀ z, μ.1 (h z) = g (μ.1 z) ∧ ν.1 (h z) = g (ν.1 z)) → μ = ν
def TowerImagesDirected : Prop := ∀ (X : Bd) (φ ψ : X.A) (y : X.Ω), ∃ ρ : X.A, ρ y ∈ X.T ∧ ∀ z ∈ X.T, ρ (φ z) ∈ X.T ∧ ρ (ψ z) ∈ X.T
def TowerImagesCountable : Prop := ∀ X : Bd, (Set.range fun φ : X.A => φ '' X.T).Countable
def Z2 : Prop := ∀ (X : Bd) (c : X.T ≃+* X.T), X.HasOddPrimeBaseCondition → (HoldsNearIdentity₂ X fun g => FixesAlgebraicNumbers g → ∀ z, c (g z) = g (c z)) → ∀ z, c z = z
def ForAllGeometricPreservingIsos (T : ∀ X Y : Bd, (X.P ≃ₜ* Y.P) → Prop) : Prop := ∀ (X Y : Bd) (α : X.P ≃ₜ* Y.P), X.HasOddPrimeBaseCondition → Y.HasOddPrimeBaseCondition → Kw α → T X Y α
def ExtendsToEndomorphismMonoids {X Y : Bd} (α : X.P ≃ₜ* Y.P) (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T) : Prop := ∀ (g : X.P) μ, ((∀ z, μ.1 z = g z) ↔ ∀ z, (B μ).1 z = α g z) ∧ ∀ ν : ConstantFixingEndomorphisms X.T, (∀ z, ν.1 (g z) = g (μ.1 z)) → ∀ z, (B ν).1 (α g z) = α g ((B μ).1 z)
def ExistsEndomorphismMonoidIso : Prop := ForAllGeometricPreservingIsos fun _ _ α => ∃ B, ExtendsToEndomorphismMonoids α B
def IsFractionMap {X Y : Bd} (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T) (A : X.A ≃* Y.A) : Prop := ∀ μ ν : ConstantFixingEndomorphisms X.T, ∀ ψ φ : X.A, (∀ z : X.T, φ z = ν.1 z ∧ φ (ψ z) = μ.1 z) → ∃ φ' : Y.A, ∀ z : Y.T, φ' z = (B ν).1 z ∧ φ' (A ψ z) = (B μ).1 z
def EndomorphismIsoGivesFractionMap : Prop := ∀ (X Y : Bd) (B : ConstantFixingEndomorphisms X.T ≃* ConstantFixingEndomorphisms Y.T), ∃ A, IsFractionMap B A ∧ IsFractionMap B.symm A.symm
def MatchesConstantsNearIdentity {X Y : Bd} (α : X.P ≃ₜ* Y.P) : Prop := ∃ τ : X.kb ≃+* Y.kb, HoldsNearIdentity₂ X fun g => ∀ (a b : X.kb) (x : X.T) (y : Y.T), (x : X.Ω) = a → (y : Y.Ω) = τ a → (g x : X.Ω) = b → (α g y : Y.Ω) = τ b
def ConjugateEmbeddingStatement : Prop := ForAllGeometricPreservingIsos fun _ _ α => MatchesConstantsNearIdentity α
def RationalTowerKeepsGeometricGroup : Prop := ∀ (n : ℕ) (X Y : Bd) (α : X.P ≃ₜ* Y.P), IsGaloisOrFiniteTower ℚ n Y.L → Y.HasOddPrimeBaseCondition ∧ ∀ g : X.P, FixesAlgebraicNumbers g → FixesAlgebraicNumbers (α g)
def OfW : Prop := W0 → P5 ∧ Z1 ∧ TowerImagesDirected ∧ TowerImagesCountable ∧ (Z1 → TowerImagesDirected → Z2) ∧ (P5 → Z1 → ExistsEndomorphismMonoidIso) ∧ (TowerImagesDirected → TowerImagesCountable → EndomorphismIsoGivesFractionMap) ∧ (TowerImagesDirected → ExistsEndomorphismMonoidIso → EndomorphismIsoGivesFractionMap → FiniteSetStabilizerStatement → GeneratorStabilizerMatching → ConjugateEmbeddingStatement) ∧ (P5 → Z1 → Z2 → ConjugateEmbeddingStatement → GrothendieckOverSubPadicTowers) ∧ (NormalSubgroupsOfOpenImage → RationalTowerKeepsGeometricGroup) ∧ (RationalTowerKeepsGeometricGroup → GrothendieckOverSubPadicTowers → GrothendieckOverRationalTowers)
end ProPGrothendieck.Birational₂
