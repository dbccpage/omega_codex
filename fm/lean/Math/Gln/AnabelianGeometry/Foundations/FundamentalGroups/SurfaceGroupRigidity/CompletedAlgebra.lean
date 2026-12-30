import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.CoefficientRings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.SkewTerms

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

variable {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A]
def wd (x : J g → A) (w : List (J g)) : A := (w.map x).prod
structure CompletedSurfaceGroupAlgebra (l : ℕ) [Fact l.Prime] (g : ℕ) (A : Type) [Ring A] [Algebra (Kb l) A] where
  u : J g → Aˣ
  Fi : ℕ → Submodule (Kb l) A
  rel : FreeGroup.lift u (surfaceWord g) = 1
  top : Fi 0 = ⊤
  mul : ∀ (m n : ℕ), ∀ a ∈ Fi m, ∀ b ∈ Fi n, a * b ∈ Fi (m + n)
  sp : ∀ n : ℕ, Fi n = Submodule.span (Kb l) {y | ∃ w : List (J g), w.length = n ∧ y = wd (fun i => (u i : A) - 1) w} ⊔ Fi (n + 1)
  existsUniqueLimit : ∀ z : ℕ → A, (∀ n, z n ∈ Fi n) → ∃! a : A, ∀ n, a - ∑ k ∈ Finset.range n, z k ∈ Fi n
  ind : ∀ (n : ℕ) (i : Fin g), LinearIndependent (Kb l) fun w : {w : List (J g) // w.length = n ∧ AvoidsGeneratorPairInfix i w} =>
    (Fi (n + 1)).mkQ (wd (fun j => (u j : A) - 1) w.1)
def CompletedSurfaceGroupAlgebra.xi (U : CompletedSurfaceGroupAlgebra l g A) (i : J g) : A := (U.u i : A) - 1
def CompletedSurfaceGroupAlgebra.DegreewiseIntegralElements (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (x : J g → A) : Set A := {z | ∀ n : ℕ, ∃ p ∈ Algebra.adjoin O (Set.range x), z - p ∈ U.Fi n}
def CompletedSurfaceGroupAlgebra.AdicClosureOfPolynomials (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (x : J g → A) : Set A :=
  {z | ∀ k : ℕ, ∃ p ∈ Algebra.adjoin O (Set.range x), ∃ y ∈ U.DegreewiseIntegralElements O x, z = p + (l : Kb l) ^ k • y}
def CompletedSurfaceGroupAlgebra.IsPowMulIntegralModDegree (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (k : ℤ) (n : ℕ) (z : A) : Prop :=
  ∃ y ∈ U.DegreewiseIntegralElements O fun i => (l : Kb l)⁻¹ • U.xi i, z - (l : Kb l) ^ k • y ∈ U.Fi n
def PadicIntImage₂ (l : ℕ) [Fact l.Prime] : Subring (Kb l) := (algebraMap ℤ_[l] (Kb l)).range
def PadicIntAdjoin₂ (z : Kb l) : Subring (Kb l) := (Algebra.adjoin ℤ_[l] {z}).toSubring
variable {F : Type} [Group F] [TopologicalSpace F]
def IsMagnusEmbeddingMap (U : CompletedSurfaceGroupAlgebra l g A) (x : J g → F) (m : F →* Aˣ) : Prop := (∀ i, m (x i) = U.u i) ∧ (∀ f, (m f : A) ∈ U.DegreewiseIntegralElements (PadicIntImage₂ l) U.xi) ∧
  ∀ k n : ℕ, IsOpen {f : F | ∃ y ∈ U.DegreewiseIntegralElements (PadicIntImage₂ l) U.xi, (m f : A) - 1 - (l : Kb l) ^ k • y ∈ U.Fi n}
def PreservesFiltration₂ (U : CompletedSurfaceGroupAlgebra l g A) (φ : A →ₐ[Kb l] A) : Prop := ∀ n : ℕ, ∀ a ∈ U.Fi n, φ a ∈ U.Fi n
def IsContinuousTwistedCocycle₂ (U : CompletedSurfaceGroupAlgebra l g A) (ab : F → T0 l g) (t : Tor l (T0 l g)) (m : F →* Aˣ) (z : F → A) : Prop :=
  (∀ a b, z (a * b) = z a + t.1 (ab a) • ((m a : A) * z b)) ∧ ∀ (n : ℕ) (χ : A →ₗ[Kb l] Kb l), U.Fi n ≤ LinearMap.ker χ → Continuous fun f => χ (z f)
def IsCocycleActionMatrix (U : CompletedSurfaceGroupAlgebra l g A) (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (m : F →* Aˣ) (i₀ : Fin g) (β : MulAut F)
    (φ : A ≃ₐ[Kb l] A) (P : (Matrix (I0 i₀) (I0 i₀) A)ˣ) : Prop := PreservesFiltration₂ U φ ∧ PreservesFiltration₂ U φ.symm ∧ (∀ f, φ (m f : A) = m (β f)) ∧
  ∀ z z' : F → A, IsContinuousTwistedCocycle₂ U ab t m z → z (x (i₀, true)) = 0 → z' (x (i₀, true)) = 0 → ∀ c : A,
    (∀ f, z' (β f) = φ (z f) + (t.1 (ab f) • (m (β f) : A) - 1) * c) → (fun i : I0 i₀ => z' (x i.1)) = P.1 *ᵥ fun i : I0 i₀ => φ (z (x i.1))
def FixesTorsionCharacter (ab : F → T0 l g) (t : Tor l (T0 l g)) (β : MulAut F) : Prop := Continuous β ∧ ∀ f, t.1 (ab (β f)) = t.1 (ab f)
def IsSupportedAtOneLetter (i₀ : Fin g) (t : Tor l (T0 l g)) : Prop := t ≠ 1 ∧ ∀ j : J g, j ≠ (i₀, true) → dd t j = 0
def CocycleActionProperties (U : CompletedSurfaceGroupAlgebra l g A) [IsTopologicalGroup F] (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (m : F →* Aˣ) (i₀ : Fin g)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) : Prop :=
  (∀ β, FixesTorsionCharacter ab t β → IsCocycleActionMatrix U x ab t m i₀ β (φ β) (P β) ∧ (∀ β', FixesTorsionCharacter ab t β' → φ (β * β') = φ β * φ β' ∧ (P (β * β')).1 = (P β).1 * (P β').1.map (φ β)) ∧
    (∀ (i j : I0 i₀) (n : ℕ), U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) (-2) n ((P β).1 i j) ∧ U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) (-2) n ((P β)⁻¹.1 i j)) ∧
    ((∀ Y : Matrix (I0 i₀) (I0 i₀) A, (P β).1 * Y.map (φ β) = Y * (P β).1) ↔ ∃ q : F, β = MulAut.conj q)) ∧
  ∀ k n : ℕ, ∃ r : ℕ, ∀ β : MulAut F, Continuous β → (∀ f, f⁻¹ * β f ∈ frattiniSeries₂ F l r) → FixesTorsionCharacter ab t β ∧ (∀ i, U.IsPowMulIntegralModDegree (PadicIntImage₂ l) k n (φ β (U.xi i) - U.xi i)) ∧
    ∀ i j : I0 i₀, U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) k n (((P β).1 - 1) i j)
def CompletedSurfaceAlgebraExists : Prop := ∀ (l g : ℕ) [Fact l.Prime], 1 ≤ g → ∃ (A : Type) (_ : Ring A) (_ : Algebra (Kb l) A), Nonempty (CompletedSurfaceGroupAlgebra l g A)
def StandardSymplecticEntry {g : ℕ} (a b : J g) : ℤ := if a.1 = b.1 then (if a.2 = b.2 then 0 else if a.2 then 1 else -1) else 0
def IsScaledSimilitudeImage {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (x : J g → A) (c c' : Kb l)
    (Q : Matrix (J g) (J g) (Kb l)) : Prop := c ≠ 0 ∧ c' ∈ O ∧ (∀ i j, Q i j ∈ O) ∧ (∀ i, U.xi i = c • ∑ j, Q i j • x j) ∧
  ∃ lam ∈ O, c = lam * c' ∧ Qᵀ * (of fun a b => (StandardSymplecticEntry a b : Kb l)) * Q = lam • of fun a b => (StandardSymplecticEntry a b : Kb l)
def AuxiliaryStatementTen : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (O : Subring (Kb l)) (x : J g → A) (c c' : Kb l) (Q : Matrix (J g) (J g) (Kb l)), IsScaledSimilitudeImage U O x c c' Q → ∀ i : Fin g,
  ∃ co : A ≃ₗ[Kb l] ({w : List (J g) // AvoidsGeneratorPairInfix i w} → Kb l), (∀ (n : ℕ) (z : A), z ∈ U.Fi n ↔ ∀ v, v.1.length < n → co z v = 0) ∧
    (∀ z : A, z ∈ U.DegreewiseIntegralElements O x ↔ ∀ v, co z v ∈ O) ∧ (∀ v v', co (wd x v.1) v' = if v = v' then 1 else 0) ∧
    ∀ w : List (J g), ∃ p : {w : List (J g) // AvoidsGeneratorPairInfix i w} →₀ ℤ, (∀ v ∈ p.support, v.1.length = w.length) ∧
      (∀ (R : Type) [Ring R] (y : J g → R), ∑ k : Fin g, (y (k, true) * y (k, false) - y (k, false) * y (k, true)) = 0 →
        (w.map y).prod = p.sum fun v a => a • (v.1.map y).prod) ∧
      ∀ v, (v.1.length ≤ w.length → co (wd x w) v = (p v : Kb l)) ∧ ∃ a ∈ O, co (wd x w) v = c' ^ (v.1.length - w.length) * a
def SurfaceAlgebraUnitEvaluation : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A), 1 ≤ g → ∀ y : J g → Aˣ, (∀ i, (y i : A) - 1 ∈ U.Fi 1) → FreeGroup.lift y (surfaceWord g) = 1 →
  ∃! φ : A →ₐ[Kb l] A, PreservesFiltration₂ U φ ∧ ∀ i, φ (U.u i : A) = y i
def TruncatedMagnusAlgebra : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∃ m : F →* Aˣ, IsMagnusEmbeddingMap U x m ∧ ∀ f, (m f : A) - 1 - ∑ i, algebraMap ℤ_[l] (Kb l) (ab f i) • U.xi i ∈ U.Fi 2
def InnerOfInnerOnAlgebra : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ m : F →* Aˣ, IsMagnusEmbeddingMap U x m → ∀ (β : MulAut F) (y : Aˣ), (∀ f, m (β f) = y * m f * y⁻¹) → ∃ q : F, β = MulAut.conj q
def SurfaceAlgebraWordProperty : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ m : F →* Aˣ, IsMagnusEmbeddingMap U x m → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)), IsSupportedAtOneLetter i₀ t → ∀ v : I0 i₀ → A, ∃! z : F → A, IsContinuousTwistedCocycle₂ U ab t m z ∧ z (x (i₀, true)) = 0 ∧ (∀ i : I0 i₀, z (x i.1) = v i) ∧
  ((∀ i, v i ∈ U.DegreewiseIntegralElements (PadicIntImage₂ l) U.xi) → ∀ (f : F) (n : ℕ), U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) (-1) n (z f))
def AuxiliaryPrimeStatement₂ : Prop := ∀ (l g : ℕ) [Fact l.Prime] (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (x : J g → F) (ab : F → T0 l g), 3 ≤ g → IsSurfacePresentation₂ l x ab → ∀ m : F →* Aˣ, IsMagnusEmbeddingMap U x m → ∀ (i₀ : Fin g) (t : Tor l (T0 l g)), IsSupportedAtOneLetter i₀ t → ∃ (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), CocycleActionProperties U x ab t m i₀ φ P

end OuterAction₂
end G
end PadicSections
