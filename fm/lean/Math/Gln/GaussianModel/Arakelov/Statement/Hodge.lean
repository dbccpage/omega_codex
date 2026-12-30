import Gln.GaussianModel.Varieties.Statement
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
namespace Arakelov.Statement
open MvPolynomial GaussianVarieties GaussianVarieties.Statement Setting ComplexConjugate
open Complex (I)
open scoped ContDiff

section
variable {X : Factor} {n : ℕ}

abbrev DiffForm (X : Factor) (n : ℕ) := (X.Var → ℂ) → (X.Var → ℂ) [⋀^Fin n]→L[ℝ] ℂ

def IsForm (α : DiffForm X n) : Prop := ContDiffOn ℝ ∞ α {0}ᶜ ∧
  ∀ x ≠ 0, ∀ t ≠ (0 : ℂ), ∀ (c : Fin n → ℂ) v, α (t • x) (fun i => t • v i + c i • x) = α x v

def along {A : Type} [CommRing A] [Algebra A ℂ] (f : MvPolynomial X.Var A) (x v : X.Var → ℂ) : ℂ := ∑ j, aeval x (pderiv j f) * v j

def Tangent (x : X.Var → ℂ) (v : Fin n → X.Var → ℂ) : Prop := x ≠ 0 ∧ ∀ f ∈ X.eqs, aeval x f = 0 ∧ ∀ i, along f x (v i) = 0

def IsPure (p q : ℕ) (α : DiffForm X n) : Prop := p + q = n ∧ IsForm α ∧ (∀ x v, Tangent x v → extDeriv α x v = 0) ∧
  ∀ x v (z : ℂ), Tangent x v → α x (z • v) = z ^ p * conj z ^ q * α x v
end

variable [Setting] {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} (T : EquivariantWeilCohomology γ modulus σ fun z => actOp z)

structure Comparison where
  emb : Qbar →+* ℂ
  cls {X n} : DiffForm X n →ₗ[ℂ] T.H X
  span (X n) : T.deg X n = .span ℂ {cls α | (α : DiffForm X n) (p) (q) (_ : IsPure p q α)}
  restrict {X n} {α : DiffForm X n} : IsForm α → (∀ x v, Tangent x v → α x v = 0) → cls α = 0
  exact {X n} {α : DiffForm X n} : IsForm α → cls (extDeriv α) = 0
  wedge {X m n p q p' q'} {α : DiffForm X m} {β : DiffForm X n} {δ : DiffForm X (m + n)} : IsPure p q α → IsPure p' q' β → IsForm δ →
    (∀ x v, Tangent x v → m.factorial * n.factorial * δ x v =
      ∑ s : Equiv.Perm _, s.sign • (α x (v ∘ s ∘ Fin.castAdd n) * β x (v ∘ s ∘ Fin.natAdd m))) → cls δ = cls α * cls β
  pull {X Y n p q} (g : Morphism X Y) {α : DiffForm Y n} {β : DiffForm X n} : IsPure p q α → IsForm β →
    (∀ e (f : Y.Var → MvPolynomial X.Var ℚ), (∀ j, (f j).IsHomogeneous e) → (∀ y, ∃ c, ∀ j, aeval y.1.rep (f j) = c * (g y).1.rep j) →
      ∀ x v, Tangent x v → aeval x ∘ f ≠ 0 → β x v = α (aeval x ∘ f) fun i j => along (f j) x (v i)) → cls β = T.pull g (cls α)
  hyperplane {X} {α : DiffForm X 2} : IsForm α → (∀ x u v, Tangent x ![u, v] →
    α x ![u, v] = (star u ⬝ᵥ v / star x ⬝ᵥ x - star u ⬝ᵥ x * star x ⬝ᵥ v / (star x ⬝ᵥ x) ^ 2).im / Real.pi) → cls α = T.ω
  point {X} (x : X.points Qbar) {α : DiffForm X 0} : IsPure 0 0 α →
    X.d.factorial * T.integral ((1 - T.cl (α := Unit) {(vanishing {x} 1, 1)}) * cls α) = α (emb ∘ x.1.rep) ![]

structure IsWeil (v : L.Place) (h : ℂˣ →ₜ* Z) (j : Z) : Prop where
  injective : Function.Injective h
  modulus_eq (z : ℂˣ) : modulus (h z) = ‖(z : ℂ)‖ ^ 2
  sq : j * j = h (-1)
  comm (z) : j * h z = h (star z) * j
  fixes (g) : Fixes g v ↔ ∃ z, g = h z ∨ g = j * h z

def IsInfinite (v : L.Place) : Prop := ∀ t > 0, ∃ z, modulus z = t ∧ Fixes z v

def HodgeTheoryAtInfinitePlaces : Prop := (∃ v, IsInfinite v) ∧ ∀ v, IsInfinite v → (∃ h j, IsWeil v h j) ∧ ∀ h j, IsWeil v h j →
  ∃ c : Comparison T, ∀ X n p q (α : DiffForm X n), IsPure p q α →
    (∀ z : ℂˣ, T.act (h z) (c.cls α) = (z ^ p * conj (z : ℂ) ^ q) • c.cls α) ∧ ∀ β : DiffForm X n,
      ((∀ x v, β x v = α (star x) (star v)) → T.act j (c.cls α) = I ^ n • c.cls β) ∧
      ((∀ x v, β x v = conj (α x v)) → Even n → T.conj (c.cls α) = I ^ (p - q : ℤ) • c.cls β)

end Arakelov.Statement
