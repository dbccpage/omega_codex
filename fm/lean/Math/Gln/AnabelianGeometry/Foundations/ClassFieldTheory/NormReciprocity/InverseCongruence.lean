import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.BasisIndependence
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem pow_lt_one_of_ne_zero_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (g : Γ) (h0 : g ≠ 0) (h1 : g < 1) (m : ℕ)
    (hm : m ≠ 0) : g ^ m < 1 := by
  have hu : Units.mk0 g h0 < 1 := by rw [← Units.val_lt_val]; simpa using h1
  have := pow_lt_one' hu hm
  rw [← Units.val_lt_val] at this
  simpa using this

theorem eq_zero_of_zpow_eq_one_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (g : Γ) (h0 : g ≠ 0) (h1 : g < 1) (n : ℤ)
    (h : g ^ n = 1) : n = 0 := by
  have hu : Units.mk0 g h0 < 1 := by rw [← Units.val_lt_val]; simpa using h1
  have hu' : 1 < (Units.mk0 g h0)⁻¹ := one_lt_inv'.2 hu
  have hv : ((Units.mk0 g h0)⁻¹) ^ n = (Units.mk0 g h0)⁻¹ ^ (0 : ℤ) := by
    rw [zpow_zero, inv_zpow', ← Units.val_inj]
    simp [h]
  exact (zpow_right_strictMono hu').injective hv

theorem eq_one_of_le_one_of_inv_le_one_withZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (g : Γ) (h0 : g ≠ 0) (h1 : g ≤ 1)
    (h2 : g⁻¹ ≤ 1) : g = 1 :=
  le_antisymm h1 (by simpa using (inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem adjoin_singleton_inv_eq {ka K : Type} [Field ka] [Field K] [Algebra ka K] (a : K) :
    IntermediateField.adjoin ka ({a⁻¹} : Set K) = IntermediateField.adjoin ka ({a} : Set K) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self ka a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self ka a⁻¹)
    rwa [inv_inv] at this

theorem algebraMap_coeff_det_leftMulMatrix_eq {ka K : Type} [Field ka] [Field K] [Algebra ka K] (E E' : IntermediateField ka K) (h : E = E')
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {m : ℕ}
    (b : Module.Basis ι E K) (b' : Module.Basis ι' E' K) (e : Fin m → K) (α : Fin m →₀ ℕ) :
    algebraMap E K ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det.coeff α) =
      algebraMap E' K ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b' (e i))).det.coeff α) := by
  subst h
  rw [det_oneAddGenericMatrix_basis_indep b b' e]

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_algebraMap_const_eq_one₄ (V : B.HPlace ka K) (c : ka) (hc : c ≠ 0) : V.1.valuation (algebraMap ka K c) = 1 := by
  have h0 : algebraMap ka K c ≠ 0 := (map_ne_zero _).2 hc
  refine eq_one_of_le_one_of_inv_le_one_withZero _ ((Valuation.ne_zero_iff _).2 h0) ((ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)) ?_
  rw [← map_inv₀, ← map_inv₀]
  exact (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c⁻¹)

theorem divisor_apply_eq_zero_of_valuation_eq_one (V : B.HPlace ka K) (t : K) (ht : B.IsUnif V t) (a : K) (D : B.HDiv ka K)
    (hD : B.IsDivOf ka K a D) (h1 : V.1.valuation a = 1) : D V = 0 := by
  have := hD V t ht
  rw [h1] at this
  exact eq_zero_of_zpow_eq_one_of_lt_one _ (B.Voc_unif_ne_zero V ht) ht.1 _ this.symm

theorem valuation_eq_one_of_og_sub_one (V : B.HPlace ka K) (t : K) (ht : B.IsUnif V t) (a : K) (μ : ℕ) (hμ : 1 ≤ μ)
    (hog : Og V (a - 1) μ) : V.1.valuation (a - 1) < 1 ∧ V.1.valuation a = 1 := by
  have h1 := hog t ht
  rw [zpow_natCast] at h1
  have h2 := lt_of_le_of_lt h1 (pow_lt_one_of_ne_zero_of_lt_one _ (B.Voc_unif_ne_zero V ht) ht.1 μ (by omega))
  refine ⟨h2, ?_⟩
  have := Valuation.map_one_add_of_lt _ h2
  rwa [add_sub_cancel] at this

theorem order_inv_sub_one_of_order_sub_one (V : B.HPlace ka K) (a : K) (μ : ℕ) (hμ : 1 ≤ μ) (hex : ∃ t, B.IsUnif V t)
    (hog : Og V (a - 1) μ) : Og V (a⁻¹ - 1) μ := by
  obtain ⟨t0, ht0⟩ := hex
  obtain ⟨-, hva⟩ := valuation_eq_one_of_og_sub_one V t0 ht0 a μ hμ hog
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hva
    exact zero_ne_one hva
  intro t ht
  have e1 : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
  rw [e1, map_mul, Valuation.map_neg, map_inv₀, hva, inv_one, mul_one]
  exact hog t ht

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
