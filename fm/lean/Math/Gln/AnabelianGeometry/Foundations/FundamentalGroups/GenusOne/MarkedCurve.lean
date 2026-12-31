import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.CofinitePlaces

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open B

variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

def CarriesPlace₂ (σ : Y ≃ₐ[k] Y) (V W : HPlace k Y) : Prop :=
  ∀ x : Y, x ∈ W.1 ↔ σ.symm x ∈ V.1

def ValIs (V : HPlace k Y) (y : Y) (o : Option k) : Prop :=
  match o with
  | some c => V.1.valuation (y - algebraMap k Y c) < 1
  | none => 1 < V.1.valuation y

variable (k Y) in
structure Tri (A : Type) [AddCommGroup A] where
  tr : Multiplicative A →* (Y ≃ₐ[k] Y)
  O : HPlace k Y
  Q : HPlace k Y
  y : Y
  io : Y ≃ₐ[k] Y
  z : A → Option k

def IsFreeGenusOneAction {A : Type} [AddCommGroup A] (l : ℕ) (t₀ t₁ t₂ : A) (T : Tri k Y A) : Prop :=
  IsAlgClosed k ∧ IsFunField k Y ∧ IsGenus k Y 1 ∧ Finite A ∧ (∃ m : ℕ, Nat.card A = l ^ m) ∧
  9 ≤ Nat.card A ∧
  (∀ a : A, a ≠ 0 → ∀ V : HPlace k Y, ¬ CarriesPlace₂ (T.tr (Multiplicative.ofAdd a)) V V) ∧
  T.io * T.io = 1 ∧ T.io ≠ 1 ∧
  (∀ x : Y, T.io x = x ↔ x ∈ IntermediateField.adjoin k ({T.y} : Set Y)) ∧
  CarriesPlace₂ T.io T.O T.Q ∧
  (∀ (a : A) (V : HPlace k Y), CarriesPlace₂ (T.tr (Multiplicative.ofAdd a)) T.O V → ValIs V T.y (T.z a)) ∧
  T.z t₀ = some 0 ∧ T.z t₁ = some 1 ∧ T.z t₂ = none

end GenusOneLevelSubgroup
end G
end PadicSections
