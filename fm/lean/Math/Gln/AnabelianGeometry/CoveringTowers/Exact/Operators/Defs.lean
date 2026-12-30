import Mathlib

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Topology

variable (k : Type) [Field k] {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

def regular : Representation k T (LocallyConstant T k) where
  toFun x := LocallyConstant.comapₗ k ⟨(x⁻¹ * ·), by fun_prop⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

@[simp]
theorem regular_apply (x y : T) (f : LocallyConstant T k) : regular k x f y = f (x⁻¹ * y) := rfl

def indicator (U : OpenSubgroup T) : LocallyConstant T k := .charFn k U.isClopen

open Classical in
theorem indicator_apply (U : OpenSubgroup T) (x : T) : indicator k U x = if x ∈ U then 1 else 0 := by
  simp [indicator, LocallyConstant.coe_charFn, Set.indicator_apply]

def IsRigid {E : Type} (γ : E → T →* T) : Prop :=
  ∀ ν : MonoidAlgebra k T, ν ≠ 0 → ∃ (F : Finset E) (U : OpenSubgroup T), ∀ I : Ideal (MonoidAlgebra k T),
    (∀ e ∈ F, MonoidAlgebra.mapDomainAlgHom k k (γ e) ν ∈ I) →
    (∀ᶠ x in 𝓝 1, .single x 1 - 1 ∈ I) → ∀ x ∈ U, .single x 1 - 1 ∈ I

variable {k} {H H' : Type} [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
  (τ : T → Module.End k H)

def Intertwines (τ' : T → Module.End k H') (f : H →ₗ[k] H') : Prop := ∀ x t, f (τ x t) = τ' x (f t)

def invariants (L : OpenSubgroup T) : Submodule k H where
  carrier := {t | ∀ x ∈ L, τ x t = t}
  zero_mem' := by simp
  add_mem' h h' x hx := by rw [map_add, h x hx, h' x hx]
  smul_mem' c _ h x hx := by rw [map_smul, h x hx]

def HasOpenTraceIdeal : Prop :=
  ∀ᶠ x : T in 𝓝 1, regular k x - 1 ∈ Submodule.span k
    {X | ∃ α β, Intertwines τ (regular k) α ∧ Intertwines (regular k) τ β ∧ X = α ∘ₗ β}

def HasEnoughCoefficients : Prop :=
  Submodule.span k {f | ∃ α t, Intertwines τ (regular k) α ∧ f = α t} = ⊤

def HasBoundedCodimension : Prop :=
  ∀ U : OpenSubgroup T, ∃ b : ℕ, ∀ L : OpenSubgroup T, ∀ A ≤ invariants τ L,
    (∀ β, Intertwines (regular k) τ β → ∀ x ∈ U, β (regular k x (indicator k L) - indicator k L) ∈ A) →
    Module.finrank k (invariants τ L) ≤ Module.finrank k A + b

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
