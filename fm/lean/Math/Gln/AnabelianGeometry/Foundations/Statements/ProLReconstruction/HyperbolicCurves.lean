import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

def inertiaSet (F L : Type) [Field F] [Field L] [Algebra F L] (W : ValuationSubring L) :
    Set (L ≃ₐ[F] L) :=
  {σ | (∀ a : L, σ a ∈ W ↔ a ∈ W) ∧ ∀ a : L, a ∈ W → W.valuation (σ a - a) < 1}

def hcOverS {ka K : Type} [Field ka] [Field K] [Algebra ka K] (L : Type) [Field L] [Algebra K L]
    (S : Finset (B.HPlace ka K)) (W : ValuationSubring L) : Prop :=
  ∃ V ∈ S, W.comap (algebraMap K L) = V.1

noncomputable def hcDegS {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) : ℤ :=
  ∑ V ∈ S, (V.deg : ℤ)

def hcUnramOff (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)) : Prop :=
  ∀ W : ValuationSubring E, W ≠ ⊤ → ¬ hcOverS E S W → inertiaSet (ConstantFieldCompositum₃ ka K) E W = {1}

noncomputable def hcProL (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
  ⨆ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E}, E.1

noncomputable abbrev hcM (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : IntermediateField K (AlgebraicClosure K) :=
  (hcProL ka K l S).restrictScalars K

abbrev hcGal (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : Type :=
  hcM ka K l S ≃ₐ[K] hcM ka K l S

def hcActsAs (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) (g : hcGal ka K l S) (j : ℕ) : Prop :=
  ∀ x : hcM ka K l S, (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) →
    g x = x ^ (Nat.card ka ^ j)

def inertiaGroupsOver (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : Set (Set (hcGal ka K l S)) :=
  {I | ∃ W : ValuationSubring (hcM ka K l S), W ≠ ⊤ ∧ hcOverS (hcM ka K l S) S W ∧
    I = inertiaSet K (hcM ka K l S) W}

end G

def ProLAnabelianHyperbolicInertia : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → l ≠ p →
  ∀ (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [CharP ka₁ p] [Field ka₂] [Finite ka₂]
    [CharP ka₂ p] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ),
    Nat.card ka₁ = Nat.card ka₂ → B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    B.IsGenus ka₁ K₁ g₁ → B.IsGenus ka₂ K₂ g₂ →
    0 < 2 * g₁ - 2 + G.hcDegS S₁ → 0 < 2 * g₂ - 2 + G.hcDegS S₂ →
    ∀ al : G.hcGal ka₂ K₂ l S₂ ≃ₜ* G.hcGal ka₁ K₁ l S₁,
      (∀ (g : G.hcGal ka₂ K₂ l S₂) (j : ℕ), j ≤ 1 →
        (G.hcActsAs ka₂ K₂ l S₂ g j ↔ G.hcActsAs ka₁ K₁ l S₁ (al g) j)) →
      (∀ I : Set (G.hcGal ka₂ K₂ l S₂),
        I ∈ G.inertiaGroupsOver ka₂ K₂ l S₂ ↔ al '' I ∈ G.inertiaGroupsOver ka₁ K₁ l S₁) →
      ∃ th : G.hcM ka₂ K₂ l S₂ ≃+* G.hcM ka₁ K₁ l S₁,
        ∀ (g : G.hcGal ka₂ K₂ l S₂) (x : G.hcM ka₂ K₂ l S₂), al g (th x) = th (g x)

end PadicSections
