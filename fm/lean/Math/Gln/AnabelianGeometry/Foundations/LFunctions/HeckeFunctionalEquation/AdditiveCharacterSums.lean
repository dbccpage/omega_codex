import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochCardinality

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem sum_addChar_linearForm_submodule {R : Type} [Field R] (ψ : AddChar ka R) (hψ : ψ ≠ 1)
    (T : Finset K) (W : Submodule ka K) (hT : ∀ a, a ∈ T ↔ a ∈ W) (lam : K →ₗ[ka] ka) :
    ∑ a ∈ T, ψ (lam a) = if ∀ a ∈ W, lam a = 0 then (T.card : R) else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [h a ((hT a).1 ha), AddChar.map_zero_eq_one, Nat.cast_one]
  · push Not at h
    obtain ⟨a0, ha0, hl⟩ := h
    obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 1 := by
      by_contra hc; push Not at hc; exact hψ (by ext y; rw [hc y, AddChar.one_apply])
    set a1 := (x / lam a0) • a0 with ha1
    have ha1W : a1 ∈ W := W.smul_mem _ ha0
    have hla1 : lam a1 = x := by
      rw [ha1, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl]
    have hS : ∑ a ∈ T, ψ (lam a) = ψ x * ∑ a ∈ T, ψ (lam a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun a => a - a1) (fun a => a + a1) ?_ ?_ ?_ ?_ ?_
      · intro a ha; exact (hT _).2 (W.sub_mem ((hT a).1 ha) ha1W)
      · intro a ha; exact (hT _).2 (W.add_mem ((hT a).1 ha) ha1W)
      · intro a _; simp
      · intro a _; simp
      · intro a _
        rw [map_sub, ← AddChar.map_add_eq_mul, hla1, add_sub_cancel]
    have h2 : (ψ x - 1) * ∑ a ∈ T, ψ (lam a) = 0 := by
      rw [sub_mul, one_mul, ← hS, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hx)

def differentialLinearForm {X : Type} (om : (X → K) →ₗ[ka] ka) (ξ : X → K) : K →ₗ[ka] ka where
  toFun a := om (a • ξ)
  map_add' a b := by rw [add_smul, map_add]
  map_smul' c a := by rw [smul_assoc, map_smul, RingHom.id_apply]

theorem differentialLinearForm_apply {X : Type} (om : (X → K) →ₗ[ka] ka) (ξ : X → K) (a : K) :
    differentialLinearForm om ξ a = om (a • ξ) := rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
