import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisorUniquenessFibre

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem place_valuation_zpow_inj {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {m n : ℤ}
    (h : V.1.valuation t ^ m = V.1.valuation t ^ n) : m = n := by
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  exact zpow_right_injective₀ (zero_lt_iff.2 t0) (ne_of_lt ht.1) h

theorem div_uniq {f : C.F} {X Y : C.Dv} (hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V))
    (hX : B.IsDivOf Ω C.F f X) (hY : B.IsDivOf Ω C.F f Y) : X = Y := by
  ext V
  exact place_valuation_zpow_inj (hu V) ((hX V _ (hu V)).symm.trans (hY V _ (hu V)))

theorem div_quot {f g : C.F} {X Y : C.Dv} (hX : B.IsDivOf Ω C.F f X) (hY : B.IsDivOf Ω C.F g Y)
    (_hg : g ≠ 0) : B.IsDivOf Ω C.F (f / g) (X - Y) := by
  intro V t ht
  have t0 : V.1.valuation t ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
  rw [map_div₀, hX V t ht, hY V t ht, Finsupp.sub_apply, zpow_sub₀ t0]

theorem div_const {f : C.F} {X : C.Dv} (hX : B.IsDivOf Ω C.F f X) {c : Ω} (hc : c ≠ 0) :
    B.IsDivOf Ω C.F (algebraMap Ω C.F c * f) X := by
  intro V t ht
  rw [map_mul, ExpansionUnderAutomorphism.val_const C V hc, one_mul, hX V t ht]

theorem fibre {α : Type} (rp : α → α) (W : α) (X Y : α →₀ ℤ) (h : ∀ x, rp x = W → X x = Y x) :
    Finsupp.mapDomain rp X W = Finsupp.mapDomain rp Y W := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← Finsupp.mapDomain_sub]
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  apply Finset.sum_eq_zero
  intro x _
  show (Finsupp.single (rp x) ((X - Y) x)) W = 0
  rw [Finsupp.single_apply]
  split_ifs with hx
  · rw [Finsupp.sub_apply, h x hx, sub_self]
  · rfl

end DivisorUniquenessFibre

end PadicSections.G.Mv
