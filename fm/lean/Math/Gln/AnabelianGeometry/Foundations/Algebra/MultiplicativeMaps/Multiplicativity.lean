import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.ProductFormula
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.CharacterProperties

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem principalDivisor_nonneg_of_ne_basePlace {d : AutomorphicLevelData l ka K} (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {M : ℕ} {s : K}
    (hs : s ∈ B.LSp (Finsupp.single d.x0 (M : ℤ))) (h0 : s ≠ 0) {x : B.HPlace ka K}
    (hx : x ≠ d.x0) : 0 ≤ FunctionFieldLFunctionRoots.dvF ka s x := by
  obtain ⟨-, hE⟩ := FunctionFieldLFunctionRoots.isDivOf_dvF_and_nonneg_of_mem_LSp hb hs h0
  have := Finsupp.le_def.1 hE x
  simpa [Finsupp.single_apply, Ne.symm hx] using this

theorem principalDivisor_mul₃ (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) :
    FunctionFieldLFunctionRoots.dvF ka (s * t) = FunctionFieldLFunctionRoots.dvF ka s + FunctionFieldLFunctionRoots.dvF ka t := by
  obtain ⟨Ds, hDs⟩ := hb.2.2.2.2.1 s hs
  obtain ⟨Dt, hDt⟩ := hb.2.2.2.2.1 t ht
  rw [FunctionFieldLFunctionRoots.dvF_eq_of_isDivOf_of_baseP hb hDs, FunctionFieldLFunctionRoots.dvF_eq_of_isDivOf_of_baseP hb hDt]
  exact FunctionFieldLFunctionRoots.dvF_eq_of_isDivOf_of_baseP hb (LIsDivOf_mul hDs hDt)

theorem reducedCharacterMul_holds : ReducedCharacterMul := by
  intro l _ ka K _ _ _ d H s t ⟨Ms, hMs⟩ ⟨Mt, hMt⟩
  have hb := productFormulaMod_base H.1
  have h0 := H.2.2.2.2.2.2
  have hr0 : reducedPlaceCoefficient d d.x0 ≠ 0 := residueReduction_ne_zero h0
  by_cases hs : s = 0
  · subst hs; simp [reducedCharacter]
  by_cases ht : t = 0
  · subst ht; simp [reducedCharacter]
  have hst : s * t ≠ 0 := mul_ne_zero hs ht
  have hdst := principalDivisor_mul₃ hb hs ht
  set T := insert d.x0 ((FunctionFieldLFunctionRoots.dvF ka s).support ∪ (FunctionFieldLFunctionRoots.dvF ka t).support) with hT
  have hsub : insert d.x0 (FunctionFieldLFunctionRoots.dvF ka (s * t)).support ⊆ T := by
    rw [hdst]; exact Finset.insert_subset_insert _ Finsupp.support_add
  rw [reducedCharacter_eq_prod_of_support_subset d hst T hsub,
    reducedCharacter_eq_prod_of_support_subset d hs T (Finset.insert_subset_insert _ Finset.subset_union_left),
    reducedCharacter_eq_prod_of_support_subset d ht T (Finset.insert_subset_insert _ Finset.subset_union_right),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  rw [hdst, Finsupp.add_apply]
  by_cases hx : x = d.x0
  · rw [hx, zpow_add₀ hr0]
  · have h1 := principalDivisor_nonneg_of_ne_basePlace hb hMs hs hx
    have h2 := principalDivisor_nonneg_of_ne_basePlace hb hMt ht hx
    apply zpow_add'
    right
    by_cases h : FunctionFieldLFunctionRoots.dvF ka s x + FunctionFieldLFunctionRoots.dvF ka t x = 0
    · right; exact ⟨by omega, by omega⟩
    · left; exact h

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
