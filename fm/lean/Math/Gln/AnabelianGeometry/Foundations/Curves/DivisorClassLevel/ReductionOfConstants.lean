import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.ResidueDisc
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.ValueAtRationalPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem dvF_div {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : dvF κ (f / g) = dvF κ f - dvF κ g := by
  refine dvF_eq hF (div_ne_zero hf hg) fun V t ht => ?_
  rw [map_div₀, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf V t ht, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hg V t ht, Finsupp.sub_apply,
    zpow_sub₀ (B.Voc_unif_ne_zero V ht)]

theorem constantReduction_dvF_one {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F) :
    dvF κ (1 : F) = 0 :=
  dvF_eq hF one_ne_zero fun V t ht => by simp

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ] [Algebra κ F]
  [Algebra L F] {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}

theorem constantReduction_const_mem (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {a : κ} (ha : a ∈ w) : algebraMap κ F a ∈ u := by
  rw [← hR.1] at ha; exact ha

theorem reduction_of_constant (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {a : κ} (ha : w.valuation a < 1) :
    rd ⟨algebraMap κ F a, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 ha.le)⟩ = 0 := by
  have := hR.2.1
  by_contra h
  have hu : IsUnit (⟨algebraMap κ F a, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 ha.le)⟩ : u) :=
    isUnit_of_map_unit rd _ (Ne.isUnit h)
  have ha0 : a ≠ 0 := by
    rintro rfl; apply h; convert map_zero rd using 2; exact Subtype.ext (by simp)
  have h1 := (u.valuation_eq_one_iff _).1 hu
  have h2 : (algebraMap κ F a)⁻¹ ∈ u := by
    rw [← u.valuation_le_one_iff, map_inv₀]; simp [h1]
  rw [← map_inv₀] at h2
  have h3 : a⁻¹ ∈ w := by rw [← hR.1]; exact h2
  have h4 := (w.valuation_le_one_iff _).2 h3
  rw [map_inv₀] at h4
  have h5 : 1 ≤ w.valuation a := by
    have hpos : 0 < w.valuation a := by
      rw [zero_lt_iff]; simpa using ha0
    exact (inv_le_one₀ hpos).1 h4
  exact absurd ha (not_lt.2 h5)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
