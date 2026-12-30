import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants

namespace PadicSections
namespace G
namespace ConstantFrobeniusPower

open IntermediateField

variable {ka E E₁ : Type} [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
  [Algebra ka E₁] [IsScalarTower ka E E₁]

theorem frob_pow [Finite ka] (hcl : ∀ a : E, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka E))
    [FiniteDimensional E E₁] (σ : E₁ ≃ₐ[E] E₁) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ x : E₁, IsAlgebraic ka x → σ x = x ^ (Nat.card ka ^ a) := by
  have := Fintype.ofFinite ka
  have hfin : Finite (algebraicClosure ka E₁) := ConstantFieldFinite.const_finite hcl
  have := Fintype.ofFinite (algebraicClosure ka E₁)
  let f : E₁ →ₐ[ka] E₁ := (σ : E₁ →ₐ[E] E₁).restrictScalars ka
  have hf : ∀ y : E₁, f y = σ y := fun _ => rfl
  have hmaps : ∀ y : algebraicClosure ka E₁, σ (y : E₁) ∈ algebraicClosure ka E₁ := fun y => by
    rw [← hf]
    exact mem_algebraicClosure_iff.2 (IsAlgebraic.algHom f (mem_algebraicClosure_iff.1 y.2))
  let σc : algebraicClosure ka E₁ →ₐ[ka] algebraicClosure ka E₁ :=
    { toFun := fun y => ⟨σ y, hmaps y⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun y z => Subtype.ext (map_mul σ (y : E₁) z)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun y z => Subtype.ext (map_add σ (y : E₁) z)
      commutes' := fun r => Subtype.ext (f.commutes r) }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow ka (algebraicClosure ka E₁)).2 σc
  refine ⟨n.1 + Module.finrank ka (algebraicClosure ka E₁), by have := n.2; omega, ?_⟩
  intro x hx
  let y : algebraicClosure ka E₁ := ⟨x, mem_algebraicClosure_iff.2 hx⟩
  have h1 : σ x = ((σc y : algebraicClosure ka E₁) : E₁) := rfl
  have h2 := congrArg (fun g : algebraicClosure ka E₁ →ₐ[ka] algebraicClosure ka E₁ =>
    ((g y : algebraicClosure ka E₁) : E₁)) hn
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h2
  have hcard : Fintype.card (algebraicClosure ka E₁) =
      Fintype.card ka ^ Module.finrank ka (algebraicClosure ka E₁) := Module.card_eq_pow_finrank
  have h3 : y ^ Fintype.card (algebraicClosure ka E₁) = y := FiniteField.pow_card y
  rw [hcard] at h3
  have h4 := congrArg (fun z : algebraicClosure ka E₁ => (z : E₁)) h3
  simp only [SubmonoidClass.coe_pow] at h2 h4
  rw [h1, ← h2, Nat.card_eq_fintype_card, pow_add, mul_comm, pow_mul, h4]

end ConstantFrobeniusPower
end G
end PadicSections
