import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.TangentReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.Part01
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem liftKaehlerDifferential_apply_D (δ : Derivation k F F) (h : F) :
    Derivation.liftKaehlerDifferential δ (KaehlerDifferential.D k F h) = δ h := by
  exact Derivation.liftKaehlerDifferential_comp_D δ h

theorem exists_derivation_eq_mul_uniformizer [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (δ : Derivation k F F) {x : HPlace k F} {q : F} (hq : IsUnif x q) {h : F}
    (hh : x.1.valuation h ≤ 1) : ∃ h', δ h = h' * δ q ∧ x.1.valuation h' ≤ 1 := by
  obtain ⟨h', e, hv⟩ := PadicSections.Y.derivIntegralOfIntegral_holds p k F hp hF x q hq h hh
  refine ⟨h', ?_, hv⟩
  have := congrArg (Derivation.liftKaehlerDifferential δ) e
  rw [LinearMap.map_smul, liftKaehlerDifferential_apply_D, liftKaehlerDifferential_apply_D, smul_eq_mul] at this
  exact this

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem derivation_uniformizer_ne_zero₃ [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (δ : Derivation k F F) {x : HPlace k F} {q : F} (hq : IsUnif x q) {y : F} (hy : δ y = 1) :
    δ q ≠ 0 := by
  intro h0
  have hz : ∀ h : F, x.1.valuation h ≤ 1 → δ h = 0 := fun h hh => by
    obtain ⟨h', e, -⟩ := exists_derivation_eq_mul_uniformizer hp hF δ hq hh
    rw [e, h0, mul_zero]
  by_cases hy1 : x.1.valuation y ≤ 1
  · have := hz y hy1
    rw [hy] at this
    exact one_ne_zero this
  · push Not at hy1
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
    have hi : x.1.valuation y⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hy1.le
    have := hz _ hi
    rw [Derivation.leibniz_inv, hy] at this
    simp [hy0] at this

def HasValueAt (x : HPlace k F) (h : F) (c : k) : Prop := x.1.valuation (h - algebraMap k F c) < 1

theorem hasValueAt_add₃ {x : HPlace k F} {h h' : F} {a b : k} (e : HasValueAt x h a) (e' : HasValueAt x h' b) :
    HasValueAt x (h + h') (a + b) := by
  unfold HasValueAt at *
  have : h + h' - algebraMap k F (a + b) = (h - algebraMap k F a) + (h' - algebraMap k F b) := by
    rw [map_add]; ring
  rw [this]
  exact lt_of_le_of_lt (x.1.valuation.map_add _ _) (max_lt e e')

theorem hasValueAt_neg₂ {x : HPlace k F} {h : F} {a : k} (e : HasValueAt x h a) : HasValueAt x (-h) (-a) := by
  unfold HasValueAt at *
  have : -h - algebraMap k F (-a) = -(h - algebraMap k F a) := by rw [map_neg]; ring
  rw [this, Valuation.map_neg]
  exact e

theorem hasValueAt_sub {x : HPlace k F} {h h' : F} {a b : k} (e : HasValueAt x h a) (e' : HasValueAt x h' b) :
    HasValueAt x (h - h') (a - b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hasValueAt_add₃ e (hasValueAt_neg₂ e')

theorem hasValueAt_le {x : HPlace k F} {h : F} {a : k} (e : HasValueAt x h a) : x.1.valuation h ≤ 1 := by
  have : h = (h - algebraMap k F a) + algebraMap k F a := by ring
  rw [this]
  exact (x.1.valuation.map_add _ _).trans (max_le e.le ((x.1.valuation_le_one_iff _).2 (x.2.1 a)))

theorem hasValueAt_mul₃ {x : HPlace k F} {h h' : F} {a b : k} (e : HasValueAt x h a) (e' : HasValueAt x h' b) :
    HasValueAt x (h * h') (a * b) := by
  unfold HasValueAt at *
  have : h * h' - algebraMap k F (a * b) =
      (h - algebraMap k F a) * h' + algebraMap k F a * (h' - algebraMap k F b) := by
    rw [map_mul]; ring
  rw [this]
  refine lt_of_le_of_lt (x.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact mul_lt_one_of_lt_of_le e (hasValueAt_le e')
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 (x.2.1 a))) e'

theorem hasValueAt_const₂ {x : HPlace k F} (c : k) {h : F} {a : k} (e : HasValueAt x h a) :
    HasValueAt x (algebraMap k F c * h) (c * a) :=
  hasValueAt_mul₃ (by unfold HasValueAt; simp) e

theorem hasValueAt_zero {x : HPlace k F} {h : F} {a : k} (e : HasValueAt x h a) :
    x.1.valuation h < 1 ↔ a = 0 := by
  unfold HasValueAt at e
  constructor
  · intro hh
    by_contra ha
    have : algebraMap k F a = h - (h - algebraMap k F a) := by ring
    have h2 : x.1.valuation (algebraMap k F a) < 1 := by
      rw [this]
      exact lt_of_le_of_lt (x.1.valuation.map_sub _ _) (max_lt hh e)
    rw [place_valuation_algebraMap_eq_one₁₈ x ha] at h2
    exact lt_irrefl _ h2
  · rintro rfl
    simpa using e

theorem eq_div_mul_of_cross_product_eq_zero (a b : Fin 3 → k) (h0 : a 1 * b 2 - a 2 * b 1 = 0) (h1 : a 2 * b 0 - a 0 * b 2 = 0)
    (h2 : a 0 * b 1 - a 1 * b 0 = 0) (j : Fin 3) (hj : a j ≠ 0) : ∀ i, b i = b j / a j * a i := by
  intro i
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  fin_cases j <;> fin_cases i <;> simp at hj ⊢ <;>
    first | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
      linear_combination -h1 | linear_combination h2 | linear_combination -h2

end G
end PadicSections
