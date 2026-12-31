import Gln.AnabelianGeometry.TeichmullerForms.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms

variable {g : ℕ} {P : ProfiniteGrp.{0}} {k : ℕ}

def Curve.fieldOfModuli (C : Curve g) : Subfield Qbar :=
  ⨅ (σ : Qbar ≃+* Qbar) (e : C.F ≃+* C.F) (_ : ∀ c, e (algebraMap Qbar _ c) = algebraMap Qbar _ (σ c)),
    σ.toRingHom.eqLocusField (.id Qbar)

def Functional.IsStable (W : Submodule Qbar (Functional g P k)) : Prop :=
  ∀ α σ (Λ Λ' : Functional g P k), Λ.TranslatesTo α σ Λ' → Λ ∈ W → Λ' ∈ W

def Functional.IsEquivariant {W W' : Submodule Qbar (Functional g P k)} (T : W →ₗ[Qbar] W') : Prop :=
  ∀ α σ (Λ Λ' : W), Λ.1.TranslatesTo α σ Λ'.1 → (T Λ).1.TranslatesTo α σ (T Λ').1

variable (g P k) in
open Functional in
structure EachOnce : Prop where
  marking : ∀ C : Curve g, ∃ X : MarkedCurve g P, X.toCurve = C ∧ Nonempty X.Frame
  numberField : ∀ C : Curve g, NumberField C.fieldOfModuli
  translate : ∀ (Λ : Functional g P k) α σ, ∃! Λ', Λ.TranslatesTo α σ Λ'
  stable : ∀ C : CurveClass g, IsStable (summand P k C)
  endomorphisms : ∀ X : MarkedCurve g P,
    ∃ ψ : X.fieldOfModuli →+* Module.End Qbar (summand P k (Quot.mk _ X.toCurve)),
      Function.Injective ψ ∧ Set.range ψ = {T | IsEquivariant T} ∧
      ∀ c q (Λ : summand P k (Quot.mk _ X.toCurve)), Λ.1 = evaluation k X q → ψ c Λ = c.1 • Λ
  isotypic : ∀ (C : CurveClass g) (W : Submodule Qbar (Functional g P k)) (T : summand P k C →ₗ[Qbar] W),
    (∀ Λ ∈ W, Λ.IsBounded) → IsEquivariant T → ∀ Λ, (T Λ).1 ∈ summand P k C
  indecomposable : ∀ (C : CurveClass g) (W W' : Submodule Qbar (Functional g P k)), IsStable W →
    IsStable W' → Disjoint W W' → W ⊔ W' = summand P k C → W = ⊥ ∨ W' = ⊥

def MultiplicityOne : Prop :=
  ∀ g p : ℕ, 2 ≤ g → p.Prime → ∀ P, IsProSurfaceGroup p g P → ∀ᶠ k in Filter.atTop, EachOnce g P k

end MainClauses.AnabelianReciprocity.Forms
