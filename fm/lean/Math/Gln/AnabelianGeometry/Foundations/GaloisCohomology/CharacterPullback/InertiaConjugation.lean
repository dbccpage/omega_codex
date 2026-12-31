import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₆ {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← A.valuation_le_one_iff, not_le]
    have := Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)
    rw [inv_inv] at this
    rw [this.symm]; simp [hx, map_inv₀]

theorem comap_valuation_lt_one_iff_map₂ {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K →+* L)
    (x : K) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₆, valuation_lt_one_iff_eq_zero_or_inv_notMem₁₆, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem one_lt_comap_valuation_iff_map {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K →+* L)
    (x : K) : 1 < (A.comap f).valuation x ↔ 1 < A.valuation (f x) := by
  rw [← not_le, ← not_le, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem fixes_kz_of_fixes_constants {F : Type} [Field F] {p : ℕ} (g : GK (RatFunc F))
    (hg : ∀ x ∈ kSet (K := RatFunc F) p, g x = x) : ∀ x ∈ kz (F := F) p, g x = x := by
  have : kz (F := F) p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    rintro ⟨h, hh⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    show (g ^ k) x = x
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, AlgEquiv.mul_apply, hg x hx, ih ⟨i, rfl⟩]
    | pred i ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
      have h1 : g.symm x = x := by
        conv_lhs => rw [← hg x hx]
        exact g.symm_apply_apply x
      rw [show g⁻¹ x = g.symm x from rfl, h1, ih ⟨-(i : ℤ), rfl⟩]
  intro x hx
  exact (this hx) ⟨g, Subgroup.mem_zpowers g⟩

theorem offFour_comap_galois {F : Type} [Field F] (c : F) (g : GK (RatFunc F))
    (w : ValuationSubring (Cl (RatFunc F))) (hw : OffFour c w) :
    OffFour c (w.comap (g : Cl (RatFunc F) →+* Cl (RatFunc F))) := by
  have h0 : g ratFuncVariableInClosure = ratFuncVariableInClosure := g.commutes _
  have h1 : g (ratFuncVariableInClosure - 1) = ratFuncVariableInClosure - 1 := by rw [map_sub, map_one, h0]
  have h2 : g (ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c) = ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c := by
    rw [map_sub, h0, IsScalarTower.algebraMap_apply F (RatFunc F) (Cl (RatFunc F)), g.commutes]
  obtain ⟨a, b, d, e⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [comap_valuation_lt_one_iff_map₂]; change ¬ w.valuation (g ratFuncVariableInClosure) < 1; rw [h0]; exact a
  · rw [comap_valuation_lt_one_iff_map₂]; change ¬ w.valuation (g (ratFuncVariableInClosure - 1)) < 1; rw [h1]; exact b
  · rw [comap_valuation_lt_one_iff_map₂]; change ¬ w.valuation (g (ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c)) < 1
    rw [h2]; exact d
  · rw [one_lt_comap_valuation_iff_map]; change ¬ 1 < w.valuation (g ratFuncVariableInClosure); rw [h0]; exact e

theorem inertAt_conj_comap {K : Type} [Field K] (g h : GK K) (w : ValuationSubring (Cl K))
    (hh : InertAt h w) : InertAt (g⁻¹ * h * g) (w.comap (g : Cl K →+* Cl K)) := by
  obtain ⟨h1, h2⟩ := hh
  have e : ∀ a, g ((g⁻¹ * h * g) a) = h (g a) := fun a => by
    simp only [AlgEquiv.mul_apply]; exact g.apply_symm_apply _
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [ValuationSubring.mem_comap]
    change g ((g⁻¹ * h * g) a) ∈ w ↔ g a ∈ w
    rw [e]; exact h1 _
  · rw [comap_valuation_lt_one_iff_map₂]
    change w.valuation (g ((g⁻¹ * h * g) a - a)) < 1
    rw [map_sub, e]
    exact h2 _ ha

end LFunctionModPrime
end G
end PadicSections
