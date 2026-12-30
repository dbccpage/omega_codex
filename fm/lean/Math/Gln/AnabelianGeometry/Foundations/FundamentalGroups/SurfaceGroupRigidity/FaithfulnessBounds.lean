import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.DegreeOneEstimates

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

def WordRewritingModRelation : Prop := ∀ (g : ℕ) (i : Fin g) (w : List (J g)), ∃ (p : {w : List (J g) // AvoidsGeneratorPairInfix i w} →₀ ℤ) (q : List (J g) × List (J g) →₀ ℤ),
  (∀ v ∈ p.support, v.1.length = w.length) ∧ (∀ v ∈ q.support, v.1.length + v.2.length + 2 = w.length) ∧ ∀ (R : Type) [Ring R] (y : J g → R),
    (w.map y).prod = (p.sum fun v a => a • (v.1.map y).prod) +
      q.sum fun v a => a • ((v.1.map y).prod * (∑ k : Fin g, (y (k, true) * y (k, false) - y (k, false) * y (k, true))) * (v.2.map y).prod)
def RelationLeadingTerm : Prop := ∀ g n : ℕ, ∃ p : List (J g) →₀ ℤ, (∀ v ∈ p.support, 3 ≤ v.length) ∧ ∀ (R : Type) [Ring R] (b : J g → Rˣ),
  FreeGroup.lift b (surfaceWord g) = 1 → (∀ w : List (J g), w.length = n → (w.map fun j => (b j : R) - 1).prod = 0) →
    ∑ k : Fin g, ((b (k, true) : R) * b (k, false) - b (k, false) * b (k, true)) = p.sum fun v a => a • (v.map fun j => (b j : R) - 1).prod
def MapsOutOfIntegralElements : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (Λ : Subalgebra O A), 1 ≤ g → (∀ z, z ∈ Λ ↔ z ∈ U.DegreewiseIntegralElements O U.xi) →
  ∀ (B : Type) [Ring B] [Algebra O B] (b : J g → Bˣ) (n : ℕ), FreeGroup.lift b (surfaceWord g) = 1 →
    (∀ w : List (J g), w.length = n → (w.map fun j => (b j : B) - 1).prod = 0) →
    ∃ ψ : Λ →ₐ[O] B, (∀ (z : Λ) (i : J g), z.1 = U.xi i → ψ z = (b i : B) - 1) ∧ ∀ z : Λ, z.1 ∈ U.Fi n → ψ z = 0
def SurfaceAlgebraFaithfulness : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (y : A) (v : J g → A), 3 ≤ g → y - 1 ∈ U.Fi 1 → (∀ i, v i ∈ U.DegreewiseIntegralElements (PadicIntImage₂ l) U.xi ∧ v i * y = y * U.u i) → y ∈ U.DegreewiseIntegralElements (PadicIntImage₂ l) U.xi
def SingletonOrbitExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (F Q : Type) [Group F] [Group Q] [Finite Q] (a b : F →* Q) (y : MonoidAlgebra (ZMod l) Q), IsPGroup l Q →
  MonoidAlgebra.lift (ZMod l) (ZMod l) Q 1 y ≠ 0 → (∀ f, MonoidAlgebra.single (a f) 1 * y = y * MonoidAlgebra.single (b f) 1) → ∃ q : Q, ∀ f, a f * q = q * b f
def SurfaceAlgebraWordBound : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ m : F →* Aˣ, IsMagnusEmbeddingMap U x m → ∃ φ : MulAut F → A ≃ₐ[Kb l] A, (∀ β : MulAut F, Continuous β → PreservesFiltration₂ U (φ β) ∧ PreservesFiltration₂ U (φ β).symm ∧ (∀ f, φ β (m f : A) = m (β f)) ∧
    (∀ β' : MulAut F, Continuous β' → φ (β * β') = φ β * φ β') ∧ ∀ (O : Subring (Kb l)) (k : ℤ) (n : ℕ) (z : A), PadicIntImage₂ l ≤ O → U.IsPowMulIntegralModDegree O k n z → U.IsPowMulIntegralModDegree O k n (φ β z)) ∧
  ∀ k n : ℕ, ∃ r : ℕ, ∀ β : MulAut F, Continuous β → (∀ f, f⁻¹ * β f ∈ frattiniSeries₂ F l r) → ∀ (O : Subring (Kb l)) (z : A), PadicIntImage₂ l ≤ O → U.IsPowMulIntegralModDegree O 0 n z → U.IsPowMulIntegralModDegree O k n (φ β z - z)
def MatrixActionBound : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ m : F →* Aˣ, IsMagnusEmbeddingMap U x m → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)) (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), CocycleActionProperties U x ab t m i₀ φ P →
  ∃ (B : Subgroup (MulAut F)) (Θ : B →* (Matrix (I0 i₀) (I0 i₀) A ≃ₐ[Kb l] Matrix (I0 i₀) (I0 i₀) A)), (∀ β, β ∈ B ↔ FixesTorsionCharacter ab t β) ∧ (∀ (b : B) (Z : Matrix (I0 i₀) (I0 i₀) A), Θ b Z = (P b).1 * Z.map (φ b) * (P b)⁻¹.1 ∧
    (∀ n : ℕ, (∀ i k, Z i k ∈ U.Fi n) → ∀ i k, Θ b Z i k ∈ U.Fi n) ∧ (Z ∈ Gen1 i₀ U.xi → ∀ (n : ℕ) i k, U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) (-4) n (Θ b Z i k))) ∧
    ∀ k n : ℕ, ∃ r : ℕ, ∀ b : B, (∀ f, f⁻¹ * b.1 f ∈ frattiniSeries₂ F l r) → ∀ Z ∈ Gen1 i₀ U.xi, ∀ i j, U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) k n ((Θ b Z - Z) i j)
def SectionClassesAtCuspDichotomyOf : Prop := WordRewritingModRelation → RelationLeadingTerm → AuxiliaryStatementTen
def MapsOutOfIntegralElementsOf : Prop := WordRewritingModRelation → RelationLeadingTerm → AuxiliaryStatementTen → MapsOutOfIntegralElements
def UnitEvaluationReduction : Prop := MapsOutOfIntegralElements → SurfaceAlgebraUnitEvaluation
def SurfaceAlgebraFaithfulnessReduction : Prop := AuxiliaryStatementTen → WordAlgebraCenterTrivialStatement → SurfaceAlgebraFaithfulness
def InnerOfInnerOnAlgebraOfOrbit : Prop := MapsOutOfIntegralElements → SurfaceAlgebraFaithfulness → SingletonOrbitExists → InnerOfInnerOnAlgebra
def SurfaceAlgebraWordBoundReduction : Prop := AuxiliaryStatementTen → SurfaceAlgebraUnitEvaluation → SurfaceAlgebraWordBound
def KummerCharacterOfRootReduction : Prop := AuxiliaryStatementTen → SurfaceAlgebraWordBound → InnerOfInnerOnAlgebra → SurfaceAlgebraWordProperty → AuxiliaryPrimeStatement₂
def MatrixActionBoundOf : Prop := AuxiliaryStatementTen → MatrixActionBound

end OuterAction₂
end G
end PadicSections


