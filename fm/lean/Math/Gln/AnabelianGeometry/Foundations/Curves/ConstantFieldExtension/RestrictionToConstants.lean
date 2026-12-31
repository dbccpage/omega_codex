import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.FrobeniusPolynomial

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {ka' K K' : Type} [Field ka'] [Finite ka'] [Field K] [Field K'] [Algebra K K']
  [Algebra ka' K']

theorem exists_const_eq_algEquiv_const (σ : K' ≃ₐ[K] K') (a : ka') :
    ∃ c, algebraMap ka' K' c = σ (algebraMap ka' K' a) := by
  haveI := Fintype.ofFinite ka'
  have h2 : 2 ≤ Nat.card ka' := Finite.one_lt_card
  refine exists_eq_of_pow_eq_self_of_card_eq (algebraMap ka' K') (algebraMap ka' K').injective _ h2 rfl ?_ _ ?_
  · intro b
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · rw [← map_pow, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

omit [Finite ka'] in
theorem algEquiv_ext_of_eq_on_constants
    (hcl : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤)
    (σ τ : K' ≃ₐ[K] K') (h : ∀ a : ka', σ (algebraMap ka' K' a) = τ (algebraMap ka' K' a)) :
    σ = τ := by
  have hle : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) ≤
      (σ.toRingEquiv.toRingHom).eqLocusField τ.toRingEquiv.toRingHom := by
    rw [Subfield.closure_le]
    rintro z (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · change σ (algebraMap K K' c) = τ (algebraMap K K' c)
      rw [σ.commutes, τ.commutes]
    · exact h a
  rw [hcl] at hle
  ext z
  exact hle (Subfield.mem_top z)

def autRestrictConstants (σ : K' ≃ₐ[K] K') : ka' →+* ka' where
  toFun a := (exists_const_eq_algEquiv_const σ a).choose
  map_one' := (algebraMap ka' K').injective (by
    rw [(exists_const_eq_algEquiv_const σ 1).choose_spec]; simp)
  map_mul' a b := (algebraMap ka' K').injective (by
    rw [(exists_const_eq_algEquiv_const σ _).choose_spec]; simp only [map_mul]
    rw [(exists_const_eq_algEquiv_const σ a).choose_spec, (exists_const_eq_algEquiv_const σ b).choose_spec])
  map_zero' := (algebraMap ka' K').injective (by
    rw [(exists_const_eq_algEquiv_const σ 0).choose_spec]; simp)
  map_add' a b := (algebraMap ka' K').injective (by
    rw [(exists_const_eq_algEquiv_const σ _).choose_spec]; simp only [map_add]
    rw [(exists_const_eq_algEquiv_const σ a).choose_spec, (exists_const_eq_algEquiv_const σ b).choose_spec])

theorem autRestrictConstants_spec (σ : K' ≃ₐ[K] K') (a : ka') :
    algebraMap ka' K' (autRestrictConstants σ a) = σ (algebraMap ka' K' a) :=
  (exists_const_eq_algEquiv_const σ a).choose_spec

theorem autRestrictConstants_inj
    (hcl : Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤) :
    Function.Injective (autRestrictConstants (ka' := ka') (K := K) (K' := K')) := by
  intro σ τ h
  apply algEquiv_ext_of_eq_on_constants hcl
  intro a
  rw [← autRestrictConstants_spec, ← autRestrictConstants_spec, h]

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
