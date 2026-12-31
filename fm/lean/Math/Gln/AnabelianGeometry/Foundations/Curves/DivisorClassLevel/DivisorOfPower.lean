import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.SimplePoles
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem vl_max_of_reduction {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [Field F]
    [Algebra k κ] [Algebra κ F] [Algebra L F] (hL : B.IsFunField k L)
    {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L} {rp : B.HPlace κ F → B.HPlace k L}
    (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {y : B.HPlace k L} {π : L} (hπ : B.IsUnif y π)
    {x : B.HPlace κ F} (hx : rp x = y) : w.valuation (vl x (algebraMap L F π)) < 1 := by
  obtain ⟨h1, hrd⟩ := hR.2.2.1 π
  have c7 := (hR.2.2.2.2.2.2 ⟨algebraMap L F π, h1⟩ y (fun x' hx' => reductionValue_mem hR hπ hx')).2 x hx
  rw [hrd, vl_eq_of_isFunField_of_valuation_lt_one hL y π 0 (by simpa using hπ.1), map_zero, sub_zero] at c7
  exact c7

theorem dvF_pow {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f : F} (hf : f ≠ 0) (n : ℕ) : dvF κ (f ^ n) = n • dvF κ f := by
  refine dvF_eq hF (pow_ne_zero n hf) fun V t ht => ?_
  rw [map_pow, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm]

theorem divisorPower_X_ne {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
    [Algebra κ F] [Algebra L F] {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hR : IsConstantReduction (k := k) (L := L) w u rd rp) {ϖ' : κ} (h1 : w.valuation ϖ' < 1)
    (f₁ : u) : (1 : F) + algebraMap κ F ϖ' * (f₁ : F) ≠ 0 := by
  have r' := reduction_of_constant hR h1
  intro h0
  have e : (1 + ⟨_, constantReduction_const_mem hR ((w.valuation_le_one_iff _).1 h1.le)⟩ * f₁ : u) = 0 :=
    Subtype.ext (by simpa using h0)
  have := congrArg rd e
  rw [map_add, map_mul, r'] at this
  simp at this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
