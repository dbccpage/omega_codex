import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount

noncomputable section

namespace PadicSections
namespace G

open B

theorem zpow_inj_of_lt_one₂ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m = a ^ n) : m = n := by
  have hu : Units.mk0 a h0 < 1 := by
    rw [← Units.val_lt_val]; simpa using h1
  apply (zpow_right_strictAnti hu).injective
  apply Units.ext
  simpa using h

theorem isDivOf_unique_of_isAlgClosed (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (f : F) (D E : HDiv k F) (hD : IsDivOf k F f D)
    (hE : IsDivOf k F f E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k F hF).2.1 V
  exact zpow_inj_of_lt_one₂ _ (Voc_unif_ne_zero V ht) ht.1 ((hD V t ht).symm.trans (hE V t ht))

theorem divisor_deg_eq_sum (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (D : HDiv k F) : HDiv.deg D = D.sum (fun _ m => m) := by
  have h1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  unfold HDiv.deg
  simp only [h1, Nat.cast_one, mul_one]

theorem exists_isDivOf_single_sub_single_add_smul (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) (hsc : PadicSections.V.IsCharZeroOrAlgOverFinite k) (N : ℕ) (hN1 : 1 ≤ N) (hN : (N : k) ≠ 0)
    (x x₀ : HPlace k F) : ∃ (f : F) (D E : HDiv k F), f ≠ 0 ∧ IsDivOf k F f D ∧
      D = Finsupp.single x 1 - Finsupp.single x₀ 1 + (N : ℤ) • E := by
  set X : HDiv k F := Finsupp.single x 1 - Finsupp.single x₀ 1 with hXdef
  have hX : X ∈ DegreeZeroDivisors k F := by
    show HDiv.deg X = 0
    rw [divisor_deg_eq_sum k F hF, hXdef, Finsupp.sum_sub_index (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]
  obtain ⟨y, hy⟩ := PadicSections.K.picDivisibleCharZeroOrFinite_holds₂ k F hsc hF N hN1 hN (QuotientAddGroup.mk ⟨X, hX⟩)
  induction y using QuotientAddGroup.induction_on with
  | H Y =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨f, hf, hD⟩ := hy
    refine ⟨f, _, -(Y : HDiv k F), hf, hD, ?_⟩
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul]
    rw [smul_neg, ← natCast_zsmul]
    abel

end G
end PadicSections

end
