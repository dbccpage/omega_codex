import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev InvPrimePow₂ (n : ℕ) : ℝ := (p : ℝ) ^ (-(n : ℤ))

def Lev {ι Y : Type} (f : Lat p ι → Y) (n : ℕ) : Prop :=
  ∀ x y, (∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n) → f x = f y

def IsAddCharWithIntegerKernel (e : ℚ_[p] → ℂ_[p]) : Prop :=
  (∀ x y, e (x + y) = e x * e y) ∧ ∀ x, e x = 1 ↔ ‖x‖ ≤ 1

def res {X : Type} [TopologicalSpace X] (μ : Dist p X) (g : LocallyConstant X ℂ_[p]) :
    Dist p X :=
  μ ∘ₗ LinearMap.mulLeft ℂ_[p] g

def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (μ : Dist p X) (T : C(X, Y)) :
    Dist p Y :=
  μ ∘ₗ LocallyConstant.comapₗ ℂ_[p] T

def BddInd {X : Type} [TopologicalSpace X] (ν : Dist p X) (R : ℝ) : Prop :=
  ∀ f S, IsInd p f S → ‖ν f‖ ≤ R

@[simp] theorem base_res_apply {X : Type} [TopologicalSpace X] (μ : Dist p X)
    (g f : LocallyConstant X ℂ_[p]) : res p μ g f = μ (g * f) := rfl

@[simp] theorem base_push_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (μ : Dist p X) (T : C(X, Y)) (f : LocallyConstant Y ℂ_[p]) :
    push p μ T f = μ (LocallyConstant.comap T f) := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions
