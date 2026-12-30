import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.FirstChart

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

noncomputable def ConstantValueAtPlace (Q : HPlace K' F) (f : F) : K' := by
  classical
  exact if h : ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1 then h.choose else 0

noncomputable def ExpansionRemainderAtPlace (Q : HPlace K' F) (t f : F) : ℕ → F
  | 0 => f
  | n + 1 => (ExpansionRemainderAtPlace Q t f n -
      algebraMap K' F (ConstantValueAtPlace Q (ExpansionRemainderAtPlace Q t f n))) / t

noncomputable def PowerSeriesExpansionAtPlace (Q : HPlace K' F) (t f : F) : PowerSeries K' :=
  PowerSeries.mk fun n => ConstantValueAtPlace Q (ExpansionRemainderAtPlace Q t f n)

def SeriesApproximatesAtPlace (Q : HPlace K' F) (t f : F) (s : PowerSeries K') : Prop :=
  ∀ n : ℕ, ∃ r : F, Q.1.valuation r ≤ 1 ∧ f = aeval t (PowerSeries.trunc n s) + t ^ n * r

theorem constantValueAtPlace_spec (Q : HPlace K' F)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    {f : F} (hf : Q.1.valuation f ≤ 1) :
    Q.1.valuation (f - algebraMap K' F (ConstantValueAtPlace Q f)) < 1 := by
  unfold ConstantValueAtPlace
  rw [dif_pos (hres f hf)]
  exact (hres f hf).choose_spec

theorem Ps_div_le (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) {x : F}
    (hx : Q.1.valuation x < 1) : Q.1.valuation (x / t) ≤ 1 := by
  rw [map_div₀]
  exact div_le_one_of_le₀ (ht.2 x hx) zero_le

theorem expansionRemainderAtPlace_le (Q : HPlace K' F) {t : F} (ht : IsUnif Q t)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    {f : F} (hf : Q.1.valuation f ≤ 1) (n : ℕ) : Q.1.valuation (ExpansionRemainderAtPlace Q t f n) ≤ 1 := by
  induction n with
  | zero => exact hf
  | succ n ih => exact Ps_div_le Q ht (constantValueAtPlace_spec Q hres ih)

theorem seriesApproximatesAtPlace_powerSeriesExpansion (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    {f : F} (hf : Q.1.valuation f ≤ 1) : SeriesApproximatesAtPlace Q t f (PowerSeriesExpansionAtPlace Q t f) := by
  intro n
  refine ⟨ExpansionRemainderAtPlace Q t f n, expansionRemainderAtPlace_le Q ht hres hf n, ?_⟩
  induction n with
  | zero => simp [ExpansionRemainderAtPlace]
  | succ n ih =>
    conv_lhs => rw [ih]
    rw [PowerSeries.trunc_succ, map_add, aeval_monomial, PowerSeriesExpansionAtPlace, PowerSeries.coeff_mk]
    simp only [ExpansionRemainderAtPlace]
    field_simp
    ring

end Y
end PadicSections
