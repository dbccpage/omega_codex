import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter MeasureTheory
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {d : ℕ}

def Separates (v : AbsoluteValue Qbar ℝ) (u : Set F) (c : ℝ) (K : IntermediateField Qbar F)
    (z : Point F) (S : Set (Point F)) : Prop :=
  ∃ f ∈ K, Dominated v u c f ∧ z f = 1 ∧ ∀ z' ∈ S, z' f = 0

def Point.IsGenerator (z : Point F) (M : Submodule Qbar F) (γ : F) : Prop :=
  γ ∈ M ∧ γ ≠ 0 ∧ ∀ f ∈ M, f / γ ∈ z.ring

def Place.IsAway (w : Place) (p : ℕ) : Prop := ∃ ℓ, w.1 = some ℓ ∧ ℓ.1 ≠ p

variable (F) in
def Skoda : Prop :=
  ∀ (d : ℕ) (C : Coordinates F d) (W : IntermediateField Qbar F) (t e u : Set F) (a m : ℕ), W.FG →
    (∀ i, C.x i ∈ W) → IsLinearSystem W t → (∀ s ∈ t, Algebra.Smooth Qbar (chart W t s)) →
    (∀ s ∈ t, Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ((· / s) '' t)) F) → IsFree W t e →
    IsLinearSystem W u → u ⊆ sections W (t ^ a) → u.ncard ≤ m →
    ∀ f ∈ C.topForms (e * t * u ^ (m + 1)), f ∈ W →
      f ∈ Submodule.span Qbar u * (C.topForms (e * t ^ (a * m + 1)) ⊓ W.toSubalgebra.toSubmodule)

namespace PeriodMap
variable (A : PeriodMap p F)

def domain (u : Set F) : Set (Point F) := {z | u ⊆ z.stalk A.X A.t}

def IsEtaleOn (K : IntermediateField Qbar F) (U : Set (Point F)) : Prop :=
  ∀ z ∈ U, ∀ σ : F ≃ₐ[A.X] F, z.IsFixedBy ⊤ A.t σ → ∀ f ∈ K, σ f = f

def SeparationAtP : Prop :=
  ∀ (z₀ : Point F) (u₀ : Set F), u₀.Finite → z₀ ∈ A.domain u₀ →
    ∃ (u : Set F) (c : ℝ), u.Finite ∧ z₀ ∈ A.domain u ∧
      ∀ Z : IntermediateField Qbar F, Z.FG → A.X ≤ Z → A.IsEtaleOn Z (A.domain u₀) →
        ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v p = (p : ℝ)⁻¹ →
          ∀ z ∈ A.domain u, ∀ S ⊆ A.domain u, S.Finite →
            (∀ z' ∈ S, ¬ Point.SameCentre (Z ⊔ A.tower) A.t z z') → Separates v u c (Z ⊔ A.tower) z S

def fibreKernel (C : Coordinates F d) (e : Set F) (a : Point F) (s : F) : Submodule Qbar F :=
  .span Qbar {f | ∃ b ∈ chart A.tower A.t s, a b = 0 ∧
    ∃ (ω : F) (k : ℕ), ω * s ^ k ∈ C.topForms (e * A.t ^ k) ∧ f = b * ω}

end PeriodMap

namespace Tower
variable (T : Tower p F)

def FibreSeparation : Prop :=
  ∀ z₀ ∈ T.interior, ∃ (u : Set F) (h : Place → ℝ), u.Finite ∧ z₀ ∈ T.domain u ∧ Integrable h ∧
    ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ z ∈ T.domain u, ∀ w : Place, w.IsAway p →
      Separates w.abs u (Real.exp (h w)) Z z
        {z' | Point.SameCentre T.X T.t z z' ∧ ¬ Point.SameCentre Z T.t z z'}

def InequivalentSeparation (K : IntermediateField Qbar F) : Prop :=
  ∀ z₀ ∈ T.interior, ∃ (u : Set F) (h : Place → ℝ), u.Finite ∧ z₀ ∈ T.domain u ∧ Integrable h ∧
    ∀ z ∈ T.domain u, ∀ S ⊆ T.domain u, S.Finite → (∀ z' ∈ S, ¬ Point.Equivalent T.X₀ K T.t z z') →
      ∀ᵐ w : Place, w.IsAway p → Separates w.abs u (Real.exp (h w)) K z S

def SquareInterpolation : Prop :=
  ∀ z₀ ∈ T.interior, ∃ (u : Set F) (c : ℝ), u.Finite ∧ z₀ ∈ T.domain u ∧
    ∀ Z : IntermediateField Qbar F, Z.FG → T.X ≤ Z → ∀ S : Finset (Point F), ↑S ⊆ T.domain u →
      (S : Set (Point F)).Pairwise (fun z z' => ¬ Point.SameCentre (Z ⊔ T.tower) T.t z z') →
      ∀ᵐ w : Place, w.1 = none → ∀ a : Point F → Qbar, ∑ z ∈ S, w.abs (a z) ^ 2 ≤ 1 →
        ∃ f ∈ Z ⊔ T.tower, Dominated w.abs u c f ∧ ∀ z ∈ S, z f = a z

def ClassSeparation : Prop :=
  ∀ z₀ ∈ T.interior, ∃ u : Set F, u.Finite ∧ z₀ ∈ T.domain u ∧
    ∀ z ∈ T.domain u, ∃ f ∈ sections T.tower u, ∀ z' ∈ T.domain u,
      Point.Equivalent T.X₀ T.tower T.t z z' →
        (Point.SameCentre T.X T.t z z' → z' f = 1) ∧ (¬ Point.SameCentre T.X T.t z z' → z' f = 0)

def BoundaryApproximation (C : Coordinates F d) : Prop :=
  ∀ᶠ j in atTop, ∀ e, IsFree T.X T.t e → ∀ f ∈ C.topForms (e * T.t ^ j), ∀ a ∉ T.interior,
    ∀ s, a.InChart T.t s → ∃ u : Set F, u.Finite ∧ u ⊆ C.topForms (e * T.t ^ j) ∧
      ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v p = (p : ℝ)⁻¹ → ∀ ε > 0,
        ∃ f', Dominated v u ε f' ∧ f - f' ∈ T.fibreKernel C (e * T.t ^ j) a s

def FiniteOnLevels (C : Coordinates F d) : Prop :=
  ∀ᶠ j in atTop, ∀ e, IsFree T.X T.t e → ∀ Λ : C.topForms (e * T.t ^ j) →ₗ[Qbar] Qbar,
    (∀ u : Set F, u.Finite → u ⊆ C.topForms (e * T.t ^ j) → FiniteHeight u Λ) →
    ∀ Z : IntermediateField Qbar F, Z.FG → ∃ (n : ℕ) (z : Fin n → Point F) (γ : Fin n → F)
      (m : Fin n → Qbar), (∀ i, z i ∈ T.interior ∧ (z i).IsGenerator (C.topForms (e * T.t ^ j)) (γ i)) ∧
        ∀ f, f.1 ∈ Z ⊔ T.tower → Λ f = ∑ i, m i * z i (f.1 / γ i)

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
