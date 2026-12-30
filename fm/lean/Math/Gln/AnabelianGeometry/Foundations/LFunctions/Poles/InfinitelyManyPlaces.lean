import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem algebraMap_finiteField_mem_valuationSubring₂ {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (v : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ v := by
  have _ := Fintype.ofFinite ka
  set a := algebraMap ka K c
  have hq : a ^ Fintype.card ka = a := by
    rw [← map_pow, FiniteField.pow_card]
  have hq2 : 2 ≤ Fintype.card ka := by
    have := Fintype.one_lt_card (α := ka); omega
  rw [← v.valuation_le_one_iff]
  by_contra hlt
  rw [not_le] at hlt
  have h1 : v.valuation a < v.valuation a ^ Fintype.card ka := by
    calc v.valuation a = v.valuation a ^ 1 := (pow_one _).symm
      _ < v.valuation a ^ Fintype.card ka := pow_lt_pow_right₀ hlt (by omega)
  rw [← map_pow, hq] at h1
  exact lt_irrefl _ h1

theorem funFieldHasInfinitelyManyPlaces_holds : FunFieldHasInfinitelyManyPlaces := by
  intro ka K _ _ _ _ hFun
  have hC := FunctionFieldChebotarev.weak_chebotarev_holds ka K K hFun inferInstance inferInstance (AlgEquiv.refl)
  set Sv := {v : ValuationSubring K | v ≠ ⊤ ∧ ∃ w : ValuationSubring K, w.comap (algebraMap K K) = v ∧
      (∀ a, (AlgEquiv.refl : K ≃ₐ[K] K) a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation ((AlgEquiv.refl : K ≃ₐ[K] K) a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1}
  have _ : Infinite Sv := hC.to_subtype
  let F : Sv → B.HPlace ka K := fun v => ⟨v.1, fun c => algebraMap_finiteField_mem_valuationSubring₂ v.1 c, v.2.1⟩
  have hF : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact this
  have _ : Infinite (B.HPlace ka K) := Infinite.of_injective F hF
  exact Set.infinite_univ

end FunctionFieldLFunctionRoots
end G
end PadicSections
