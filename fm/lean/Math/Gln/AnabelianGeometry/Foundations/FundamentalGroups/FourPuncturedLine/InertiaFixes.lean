import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.ConstantsAreUnits

noncomputable section

namespace PadicSections
namespace G
namespace BranchRootInertia

open IntermediateField HE KummerReductionSourceData

variable {F : Type} [Field F]

theorem X_ne_C (a : F) : (RatFunc.X : RatFunc F) ≠ RatFunc.C a := by
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

theorem exists_fF_eq_algebraMap_ne_zero (c : F) (w : Fin 3) : ∃ r : RatFunc F, r ≠ 0 ∧
    fF c w = algebraMap (RatFunc F) (Cl (RatFunc F)) r := by
  fin_cases w
  · exact ⟨RatFunc.X, RatFunc.X_ne_zero, rfl⟩
  · refine ⟨RatFunc.X - 1, ?_, ?_⟩
    · intro h
      apply X_ne_C (1 : F)
      rw [map_one]; exact sub_eq_zero.mp h
    · show ratFuncVariableInClosure - 1 = _
      rw [map_sub, map_one]; rfl
  · refine ⟨RatFunc.X - RatFunc.C c, ?_, ?_⟩
    · intro h
      exact X_ne_C c (sub_eq_zero.mp h)
    · show ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c = _
      rw [map_sub, IsScalarTower.algebraMap_apply F (RatFunc F) (Cl (RatFunc F)),
        RatFunc.algebraMap_eq_C]
      rfl

section Root

variable (p : ℕ) (hp : p.Prime) [Finite F] [CharP F p] (c : F) (N : ℕ) (hN : 1 ≤ N)
  (hpN : ¬ p ∣ N) (w0 : Fin 3) (y : Cl (RatFunc F)) (hy : y ^ N = fF c w0)
include hN hy

theorem y_ne : y ≠ 0 := by
  intro h0
  obtain ⟨r, hr, he⟩ := exists_fF_eq_algebraMap_ne_zero c w0
  rw [h0, zero_pow (by omega), he] at hy
  exact hr ((map_eq_zero _).mp hy.symm)

theorem ratio_pow (g : GK (RatFunc F)) : (g y / y) ^ N = 1 := by
  have hy0 := y_ne c N hN w0 y hy
  obtain ⟨r, -, he⟩ := exists_fF_eq_algebraMap_ne_zero c w0
  rw [div_pow, ← map_pow, hy, he, AlgEquiv.commutes, div_self]
  rw [← he, ← hy]; exact pow_ne_zero _ hy0

include hp hpN in
theorem conj_ratio_and_sub_one_frobenius_fixed (g : GK (RatFunc F)) :
    ∃ n : ℕ, 1 ≤ n ∧ (g y / y) ^ (p ^ n) = g y / y ∧ (g y / y - 1) ^ (p ^ n) = g y / y - 1 := by
  have : CharP (Cl (RatFunc F)) p :=
    charP_of_injective_algebraMap (algebraMap F (Cl (RatFunc F))).injective p
  exact RootOfUnityValuation.rootOfUnity_and_sub_one_frobenius_fixed p hp N hN hpN _ (ratio_pow c N hN w0 y hy g)

include hp hpN in
theorem apply_div_self_mem_kz (g : GK (RatFunc F)) : g y / y ∈ kz (F := F) p := by
  obtain ⟨n, hn, h1, -⟩ := conj_ratio_and_sub_one_frobenius_fixed p hp c N hN hpN w0 y hy g
  exact subset_adjoin _ _ ⟨n, hn, h1⟩

include hp hpN in
theorem ratio_mul (g h : GK (RatFunc F)) (hg : g ∈ (kz (F := F) p).fixingSubgroup) :
    (g * h) y / y = (g y / y) * (h y / y) := by
  have hy0 := y_ne c N hN w0 y hy
  have hfix : g (h y / y) = h y / y :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ (apply_div_self_mem_kz p hp c N hN hpN w0 y hy h)
  have : h y = (h y / y) * y := by field_simp
  rw [AlgEquiv.mul_apply, this, map_mul, hfix]
  field_simp

include hp hpN in
theorem inert_fix (w : ValuationSubring (Cl (RatFunc F))) (hoff : OffFour c w)
    (g : GK (RatFunc F)) (hI : InertAt g w) : g y = y := by
  have hy0 := y_ne c N hN w0 y hy
  have hz : w.valuation ratFuncVariableInClosure = 1 := le_antisymm (not_lt.mp hoff.2.2.2) (not_lt.mp hoff.1)
  have hc : w.valuation (algebraMap F (Cl (RatFunc F)) c) ≤ 1 := by
    by_cases c0 : c = 0
    · simp [c0]
    have : Fintype F := Fintype.ofFinite F
    obtain ⟨n, -, hcard⟩ := FiniteField.card F p
    apply le_of_eq
    apply RootOfUnityValuation.valuation_eq_one_of_mem_kSet p hp w
    · refine ⟨n, n.pos, ?_⟩
      rw [← map_pow, ← hcard, FiniteField.pow_card]
    · exact (map_ne_zero _).mpr c0
  have hf : w.valuation (fF c w0) = 1 := by
    fin_cases w0
    · exact hz
    · show w.valuation (ratFuncVariableInClosure - 1) = 1
      exact le_antisymm ((Valuation.map_sub _ _ _).trans (by simp [hz])) (not_lt.mp hoff.2.1)
    · show w.valuation (ratFuncVariableInClosure - algebraMap F _ c) = 1
      exact le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hz.le hc)) (not_lt.mp hoff.2.2.1)
  have hvy : w.valuation y = 1 :=
    RootOfUnityValuation.val_root _ N (by omega) (by rw [← map_pow, hy, hf])
  have hyw : y ∈ w := (w.valuation_le_one_iff y).mp hvy.le
  have h1 := hI.2 y hyw
  by_contra hne
  have hζ : g y / y ≠ 1 := fun h => hne ((div_eq_one_iff_eq hy0).mp h)
  obtain ⟨n, hn, -, h2⟩ := conj_ratio_and_sub_one_frobenius_fixed p hp c N hN hpN w0 y hy g
  have hv : w.valuation (g y / y - 1) = 1 :=
    RootOfUnityValuation.valuation_eq_one_of_mem_kSet p hp w _ ⟨n, hn, h2⟩ (sub_ne_zero.mpr hζ)
  have he : g y - y = (g y / y - 1) * y := by rw [sub_mul, div_mul_cancel₀ _ hy0, one_mul]
  rw [he, map_mul, hv, hvy, one_mul] at h1
  exact lt_irrefl _ h1

end Root

end BranchRootInertia
end G
end PadicSections
