import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace K

theorem dvd_ord_of_divisor_smul {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
    [IsScalarTower k (RatFunc k) F] (n : ℤ) (D : B.HDiv k F) (f : F)
    (hf : B.IsDivOf k F f (n • D)) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) :
    n ∣ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  split_ifs with h
  · obtain ⟨t, ht, hv⟩ := h.choose_spec
    let W : B.HPlace k F := V
    have ht' : B.IsUnif W t := ⟨ht.2.1, ht.2.2⟩
    have h2 := hf W t ht'
    have hv' : W.1.valuation t ^ ((n • D) W) = W.1.valuation t ^ h.choose := by
      rw [← h2]; exact hv
    have h0 : 0 < W.1.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht.1)
    have hinj := (zpow_right_strictAnti₀ h0 ht.2.1).injective hv'
    rw [← hinj, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · exact dvd_zero _

end K
end PadicSections

end
