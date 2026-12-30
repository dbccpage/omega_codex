import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.Sieve.Basic
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem constantExtension_degrees_holds : CoprimePlaceDegrees := by
  intro ka K _ _ _ _ T hF
  obtain ⟨D, hD⟩ := FunctionFieldLFunctionRoots.existsDivisorDegreeOne_of FunctionFieldLFunctionRoots.base_holds ka K hF
  obtain ⟨hu, -, -, -, hdv, h0, -, hap, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hF
  rcases T.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨D, hD, by simp⟩
  choose t ht using hu
  obtain ⟨a, ha⟩ := hap T (fun x => t x ^ D x) t ((∑ x ∈ T, (D x).toNat : ℕ) + 1) fun x _ => ht x
  have ha' : ∀ x ∈ T, x.1.valuation a = x.1.valuation (t x) ^ D x := fun x hx => by
    rw [← map_zpow₀]
    refine Valuation.map_eq_of_sub_lt _ ((ha x hx).trans_lt ?_)
    rw [map_zpow₀]
    have := Finset.single_le_sum (f := fun x => (D x).toNat) (fun _ _ => Nat.zero_le _) hx
    exact FunctionFieldLFunctionRoots.valuation_zpow_strictAnti_of_isUnif (ht x) (Int.lt_add_one_of_le ((Int.self_le_toNat _).trans (Int.ofNat_le.2 this)))
  have a0 : a ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero _ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ (ht z)).ne' ((ha' _ hz).symm.trans (map_zero _))
  obtain ⟨E, hE⟩ := hdv a a0
  refine ⟨D - E, by rw [FunctionFieldLFunctionRoots.divisor_deg_sub₇, h0 a E a0 hE, hD, sub_zero], fun x hx => ?_⟩
  have e := (hE x _ (ht x)).symm.trans (ha' x hx)
  rw [Finsupp.sub_apply, sub_eq_zero]
  rcases lt_trichotomy (D x) (E x) with h | h | h
  · exact absurd e (FunctionFieldLFunctionRoots.valuation_zpow_strictAnti_of_isUnif (ht x) h).ne
  · exact h
  · exact absurd e (FunctionFieldLFunctionRoots.valuation_zpow_strictAnti_of_isUnif (ht x) h).ne'
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
