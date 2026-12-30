import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.FinitenessStatement
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_eq_algebraMap_of_valuation_le_one (hF : IsFunField k F) {y : F}
    (hy : ∀ V : HPlace k F, V.1.valuation y ≤ 1) : ∃ c : k, y = algebraMap k F c := by
  obtain ⟨-, -, -, h1, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hin : ∀ x : F, (∀ V : HPlace k F, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv k F) := by
    intro x hx
    apply Submodule.subset_span
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact hx V
  have h1m : (1 : F) ∈ LSp (0 : HDiv k F) := hin 1 (fun V => by simp)
  have hne : (⟨1, h1m⟩ : LSp (0 : HDiv k F)) ≠ 0 := by
    intro h; exact one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨y, hin y hy⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem exists_eq_const_mul_of_valuation_eq (hF : IsFunField k F) {S : Finset (HPlace k F)} {z z' : F}
    (hz : IsSUnitAtPlaces S z) (hz' : IsSUnitAtPlaces S z')
    (h : ∀ V ∈ S, V.1.valuation z' = V.1.valuation z) :
    ∃ c : k, z' = algebraMap k F c * z := by
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_valuation_le_one hF (y := z' / z) (fun V => by
    rw [map_div₀]
    by_cases hV : V ∈ S
    · rw [h V hV, div_self ((Valuation.ne_zero_iff _).2 hz.1)]
    · rw [hz.2 V hV, hz'.2 V hV, div_one])
  refine ⟨c, ?_⟩
  rw [← hc, div_mul_cancel₀ _ hz.1]

theorem isPthPower_algebraMap {p : ℕ} (hp : p.Prime) (c : k) : IsPthPower p (algebraMap k F c) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  exact ⟨algebraMap k F w, by rw [← map_pow, hw]⟩

end

end GenusZeroPrimeToP
end G
end PadicSections
