import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DualNumberCocycle
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SurfaceGroupRigidity.FaithfulnessBounds
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections.G.OuterAction₂
open Kal Matrix FrattiniFrame

def SeA (l : ℕ) {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] (α : E →* MulAut F) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (N : ℕ → AddSubgroup M) (B : Subgroup (MulAut F)) (ρ : B →* AddMonoid.End M) (lam : F → M →+ M) (ev : F → M) (X : Fin 2 → M →+ M) (v : ℕ),
    1 ≤ v ∧ N 0 = ⊤ ∧ Antitone N ∧ (⨅ n, N n) = ⊥ ∧ (∀ a b : F, ev (a * b) = ev a + lam a (ev b)) ∧ (∀ (b : B) (a : F), ev (b.1 a) = ρ b (ev a)) ∧ (∀ a : F, ev a = 0 → a = 1) ∧
    (∀ n : ℕ, (∀ y ∈ N n, l • y ∈ N (n + 1) ∧ (∀ a : F, lam a y - y ∈ N (n + 1)) ∧ (∀ b : B, ρ b y ∈ N n) ∧ ∀ i, X i y ∈ N (n + v)) ∧
      ∀ f : Fin 2 → M, (∀ i, f i ∈ N n) → ∑ i, X i (f i) ∈ N (n + v + 1) → ∀ i, f i ∈ N (n + 1)) ∧
    (∀ i : Fin 2, ∃ (e : E) (h : α e ∈ B), ∀ n : ℕ, ∀ y ∈ N n, ρ ⟨α e, h⟩ y - y - X i y ∈ N (n + v + 1)) ∧
    ∀ n : ℕ, ∃ r : ℕ, (∀ a ∈ frattiniSeries₂ F l r, ev a ∈ N n) ∧ ∀ β : MulAut F, Continuous β → (∀ f, f⁻¹ * β f ∈ frattiniSeries₂ F l r) → ∃ h : β ∈ B, ∀ k : ℕ, ∀ y ∈ N k, ρ ⟨β, h⟩ y - y ∈ N (k + n)
def FaithfulCocycleGroupStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (F E : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E] (α : E →* MulAut F),
  (∀ r : ℕ, IsOpen (frattiniSeries₂ F l r : Set F)) → (∀ e, Continuous (α e)) → SeA l α → B.PureGroupConclusion l F E α
def BasicCocyclesAndCorner {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] {F : Type} [Group F] [TopologicalSpace F] (U : CompletedSurfaceGroupAlgebra l g A) (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (m : F →* Aˣ) (i₀ : Fin g)
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) (z : I0 i₀ → F → A) (c : MulAut F → I0 i₀ → A) : Prop :=
  (∀ i : I0 i₀, IsContinuousTwistedCocycle₂ U ab t m (z i) ∧ z i (x (i₀, true)) = 0 ∧ ∀ k : I0 i₀, z i (x k.1) = if k = i then 1 else 0) ∧
  ∀ β : MulAut F, FixesTorsionCharacter ab t β → ∀ f : F, (fun k => z k (β f)) ᵥ* (P β).1 = fun i => φ β (z i f) + (t.1 (ab f) • (m (β f) : A) - 1) * c β i
def GroupAuxiliaryProposition : Prop := ∀ (l g : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (i₀ : Fin g)
    (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ) (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), 4 ≤ g → IsSurfacePresentation₂ l x ab → IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → Function.Injective m ∧ (∃ (z : I0 i₀ → F → A) (c : MulAut F → I0 i₀ → A), BasicCocyclesAndCorner U x ab t m i₀ φ P z c) ∧
  ∀ (z : I0 i₀ → F → A) (c : MulAut F → I0 i₀ → A), BasicCocyclesAndCorner U x ab t m i₀ φ P z c → (∀ β : MulAut F, FixesTorsionCharacter ab t β → (∀ (i : I0 i₀) (n : ℕ), U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) (-2) n (c β i)) ∧
      ∀ β' : MulAut F, FixesTorsionCharacter ab t β' → c (β * β') = (fun i => φ β (c β' i)) + c β ᵥ* (P β').1.map (φ β)) ∧
    ∀ k n : ℕ, ∃ r : ℕ, ∀ i : I0 i₀, (∀ f ∈ frattiniSeries₂ F l r, U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) k n (z i f)) ∧ ∀ β : MulAut F, Continuous β → (∀ f, f⁻¹ * β f ∈ frattiniSeries₂ F l r) → U.IsPowMulIntegralModDegree (PadicIntAdjoin₂ (t.1 (Pi.single (i₀, true) 1))) k n (c β i)
def FiltrationCongruences {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] {i₀ : Fin g} (U : CompletedSurfaceGroupAlgebra l g A) (φ : A ≃ₐ[Kb l] A) (P : (Matrix (I0 i₀) (I0 i₀) A)ˣ) (c : I0 i₀ → A) (Y : Matrix (I0 i₀) (I0 i₀) A) (w : I0 i₀ → Kb l) : Prop :=
  (∀ b, φ (U.xi b) - U.xi b ∈ U.Fi 3) ∧ (∀ i k, (P.1 - 1 - Y) i k ∈ U.Fi 2) ∧ ∀ i, c i - algebraMap (Kb l) A (w i) ∈ U.Fi 1
def K2o {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A] {F : Type} [Group F] [TopologicalSpace F] {E : Type} [Group E] {i₀ : Fin g} (U : CompletedSurfaceGroupAlgebra l g A) (α : E →* MulAut F) (ab : F → T0 l g) (t : Tor l (T0 l g))
    (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ) (c : MulAut F → I0 i₀ → A) : Prop := ∀ i : I0 i₀,
  (∀ (k : I0 i₀) (y : T0 l g), i ≠ k → ∃ (j : ℕ) (e : E), FixesTorsionCharacter ab t (α e) ∧ FiltrationCongruences U (φ (α e)) (P (α e)) (c (α e)) ((l : Kb l) ^ j • HermitianElementaryMatrix i k (lin U y) (lin U y)) 0) ∧
    ∃ (j : ℕ) (e : E), FixesTorsionCharacter ab t (α e) ∧ FiltrationCongruences U (φ (α e)) (P (α e)) (c (α e)) 0 (Pi.single i ((l : Kb l) ^ j))
def FaithfulCocycleSeparation : Prop := ∀ (l g : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : J g → F) (ab : F → T0 l g) (t : Tor l (T0 l g)) (i₀ : Fin g)
    (A : Type) [Ring A] [Algebra (Kb l) A] (U : CompletedSurfaceGroupAlgebra l g A) (m : F →* Aˣ) (φ : MulAut F → A ≃ₐ[Kb l] A) (P : MulAut F → (Matrix (I0 i₀) (I0 i₀) A)ˣ), 4 ≤ g → IsSurfacePresentation₂ l x ab → IsSupportedAtOneLetter i₀ t → IsMagnusEmbeddingMap U x m → CocycleActionProperties U x ab t m i₀ φ P → ∀ (E : Type) [Group E] (α : E →* MulAut F) (z : I0 i₀ → F → A) (c : MulAut F → I0 i₀ → A), BasicCocyclesAndCorner U x ab t m i₀ φ P z c → K2o U α ab t φ P c → SeA l α
def BasicCocyclesReduction : Prop := CyclotomicUniformizerExists → AuxiliaryStatementTen → MapsOutOfIntegralElements → SurfaceAlgebraUnitEvaluation → SurfaceAlgebraWordProperty → SurfaceAlgebraWordBound → GroupAuxiliaryProposition
def FaithfulCocycleSeparationReduction : Prop := AuxiliaryStatementTen → CyclotomicUniformizerExists → DeepTermsSmall → SurfaceAlgebraWordProperty → GroupAuxiliaryProposition → FaithfulCocycleSeparation


end PadicSections.G.OuterAction₂
