import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.Subrepresentation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SortingReducibleStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.BolIdentity (dd2 adjustedList_getD complexChar_ne_zero)

theorem main : InducedSpaceStability → ExponentListShiftRules → St_flat → JacquetFunctionals.St_hs → ArchimedeanWhittaker.St_lam → ExistsSimpleRootTestFunction → St_ell → SimpleRootFunctionalBorelLaw → SimpleRootFunctionalBounded → St_D → BolLemma → BorelFunctionalIntertwiningMap → JacquetFunctionalProportional → St_Dct → IntertwiningMapHolomorphic → St_ND0 → HolomorphicFamilyDivisionByParameter → SimpleRootConstantFormula → ReciprocalGammaFactorSimpleZeros → ExponentRepairing := by
  intro k1d lst flat hs slam rd ell bt ellc sD bol ind1 ind2 LubinTateCoverComparison mph ND0 dsl swf gz1 μ c hμ hc A B x x' y y' hlt hyA hyB hy'A hy'B
  obtain ⟨k, hk, hkB, hkA⟩ := exists_nat_exponent_sub_eq_and_re_pos x x' hlt
  have hp : A.length < A.length + B.length + 2 := by omega
  have hq : A.length + 1 < A.length + B.length + 2 := by omega
  have e1 : y + (-(k : ℤ), (k : ℂ) / 2) = x' := num2 y x' k hyA (by rw [hyB]; exact hkB)
  have e2 : y' + ((k : ℤ), -(k : ℂ) / 2) = x := num3 y' x k hy'A (by rw [hy'B]; exact hkB)
  have hne : (⟨A.length, hp⟩ : Fin (A.length + B.length + 2)) ≠ ⟨A.length + 1, hq⟩ := by
    intro e; have := congrArg Fin.val e; simp at this
  refine core k1d lst flat hs slam rd ell bt ellc sD bol ind1 ind2 LubinTateCoverComparison mph ND0 dsl swf gz1 μ c hμ hc ⟨A.length, hp⟩ ⟨A.length + 1, hq⟩ rfl k hk _ _ ?_ ?_ ?_ ?_
  · simp only [gd0, gd1]; rw [hy'B, hyB]; exact hkB
  · simp only [gd0, gd1]; rw [hy'A, hyA]; exact hkA
  · intro i
    rw [adjustedList_getD]
    by_cases h0 : i = ⟨A.length, hp⟩
    · subst h0
      rw [Equiv.swap_apply_left, if_neg hne.symm, if_pos rfl]
      simp only [gd0, gd1]; exact e2
    · by_cases h1 : i = ⟨A.length + 1, hq⟩
      · subst h1
        rw [Equiv.swap_apply_right, if_pos rfl]
        simp only [gd0, gd1]; exact e1
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, if_neg h0, if_neg h1, add_zero]
        exact gd2 A B _ _ _ _ i.val (fun e => h0 (Fin.ext e)) (fun e => h1 (Fin.ext e))
  · simp only [gd0, gd1]; exact num4 x x' hlt

end GeneralLinearForms.Proofs₂.SortingReducibleStep
