import Mathlib

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Count

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def memCount {ι : Type*} (B : ι → Submodule K V) (x : V) : ℕ :=
  Nat.card {e // x ∈ B e}

noncomputable def signedCount {ι κ : Type*} (B : ι → Submodule K V) (A : κ → Submodule K V)
    (x : V) : ℤ :=
  (memCount B x : ℤ) - (memCount A x : ℤ)

def IsEdgeVertexFamily {ι κ : Type*} (B : ι → Submodule K V) (A : κ → Submodule K V) : Prop :=
  (∀ e, B e = ⊤ ∨ finrank K (B e) + 1 = finrank K V) ∧
    (∀ v, finrank K (A v) + 2 ≤ finrank K V)

def signedCount_determines : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Infinite K] [FiniteDimensional K V] (hV : 2 ≤ finrank K V) {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] (B : ι → Submodule K V) (A : κ → Submodule K V) (B' : ι' → Submodule K V) (A' : κ' → Submodule K V) (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A') (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x),
    Nat.card {e // B e = ⊤} = Nat.card {e // B' e = ⊤} ∧
      (∀ W : Submodule K V, finrank K W + 1 = finrank K V →
        Nat.card {e // B e = W} = Nat.card {e // B' e = W}) ∧
      (∀ x : V, x ≠ 0 → memCount A x = memCount A' x)

def mem_iInf_iff_isMax : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {κ : Type*} [Finite κ] (A : κ → Submodule K V) (hA : (⨅ v, A v) ≠ ⊥) (x : V) (hx : x ≠ 0),
    x ∈ (⨅ v, A v) ↔ ∀ y : V, y ≠ 0 → memCount A y ≤ memCount A x

def iInf_eq_of_signedCount_eq : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Infinite K] [FiniteDimensional K V] (hV : 2 ≤ finrank K V) {ι κ ι' κ' : Type*} [Finite ι] [Finite κ] [Finite ι'] [Finite κ'] (B : ι → Submodule K V) (A : κ → Submodule K V) (B' : ι' → Submodule K V) (A' : κ' → Submodule K V) (h : IsEdgeVertexFamily B A) (h' : IsEdgeVertexFamily B' A') (hf : ∀ x : V, x ≠ 0 → signedCount B A x = signedCount B' A' x) (hA : (⨅ v, A v) ≠ ⊥) (hA' : (⨅ v, A' v) ≠ ⊥),
    (⨅ v, A v) = (⨅ v, A' v)

def witness : Prop :=
  let Bw : Fin 2 → Submodule ℚ (Fin 3 → ℚ) :=
      ![⊤, LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => ℚ) 0)]
    let Aw : Fin 1 → Submodule ℚ (Fin 3 → ℚ) := ![ℚ ∙ (Pi.single 0 1 : Fin 3 → ℚ)]
    2 ≤ finrank ℚ (Fin 3 → ℚ) ∧ IsEdgeVertexFamily Bw Aw ∧ Bw 1 ≠ ⊤ ∧
      (⨅ v, Aw v) ≠ ⊥

end AbsoluteGrothendieck.ResiduesAndForms.C.Count
