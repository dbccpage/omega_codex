import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.FibreSum

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem weilDifferential_single_div_uniformizer (hF : B.IsFunField k L) {g0 : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g0 K0 om) (x : B.HPlace k L) (T g : L) (hK : K0 x = 0) (hu : B.IsUnif x T) (hg : g ∈ x.1) :
    om (Pi.single x (g / T)) = vl x g * om (Pi.single x T⁻¹) := by
  have hT : T ≠ 0 := uniformizer_ne_zero_of_isUnif x T hu
  have hsplit : g / T = algebraMap k L (vl x g) * T⁻¹ + (g - algebraMap k L (vl x g)) / T := by
    field_simp; ring
  rw [hsplit, Pi.single_add, map_add, linearMap_single_const_mul, single_kill hW x ((g - algebraMap k L (vl x g)) / T) ?_, add_zero]
  intro u hu'
  rw [hK, neg_zero, zpow_zero, map_div₀]
  have hv : x.1.valuation (g - algebraMap k L (vl x g)) ≤ x.1.valuation T := hu.2 _ (valuation_sub_vl_lt_one hF x g hg)
  have hT0 : 0 < x.1.valuation T := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hT
  exact div_le_one_of_le₀ hv hT0.le

omit [IsAlgClosed k] in
theorem weilDifferential_single_eq_zero_of_mem {g0 : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g0 K0 om) (x : B.HPlace k L) (f : L) (hK : 0 ≤ K0 x) (hf : f ∈ x.1) :
    om (Pi.single x f) = 0 := by
  refine single_kill hW x f fun u hu => ?_
  have hu0 : 0 < x.1.valuation u := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact uniformizer_ne_zero_of_isUnif x u hu
  calc x.1.valuation f ≤ 1 := (x.1.valuation_le_one_iff _).2 hf
    _ = x.1.valuation u ^ (0 : ℤ) := by rw [zpow_zero]
    _ ≤ x.1.valuation u ^ (-(K0 x)) := zpow_le_zpow_right_of_le_one₀ hu0 hu.1.le (by omega)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
