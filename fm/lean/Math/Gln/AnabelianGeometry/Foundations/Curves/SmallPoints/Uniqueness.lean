import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncLinearPrimes

theorem eq_pl_of_overPt {k : Type} [Field k] (x : Option k) (V : B.HPlace k (RatFunc k))
    (hV : OverPt x V) : V = pl (x.map (fun c => ue c)) := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  cases x with
  | some c =>
    have h : (pl o).1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 := hV
    rw [pl_valuation_lt_one_iff, RatFunc.algebraMap_eq_C] at h
    cases o with
    | none =>
      rw [wv_none_X_sub_C, ← exp_zero, exp_lt_exp] at h
      exact absurd h (by norm_num)
    | some u =>
      rw [(wv_some_X_sub_C_ne_one_iff u c).1 (ne_of_lt h)]
      rfl
  | none =>
    have h : 1 < (pl o).1.valuation RatFunc.X := hV
    rw [one_lt_pl_valuation_iff] at h
    cases o with
    | none => rfl
    | some u =>
      have hle := wv_some_polynomial_le_one u (Polynomial.X : k[X])
      rw [RatFunc.algebraMap_X] at hle
      exact absurd h (not_lt.2 hle)

theorem place_over_point_unique : PlaceOverPointUnique := by
  intro k _ x V V' hV hV'
  rw [eq_pl_of_overPt x V hV, eq_pl_of_overPt x V' hV']

end HR
end G
end PadicSections
