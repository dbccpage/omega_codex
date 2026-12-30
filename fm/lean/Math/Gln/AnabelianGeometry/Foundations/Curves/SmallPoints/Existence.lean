import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroCalculus
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncLinearPrimes

theorem pl_valuation_lt_one_iff {k : Type} [Field k] (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    (pl o).1.valuation x < 1 ↔ wv o x < 1 :=
  (pl_valuation_isEquiv_wv o).lt_one_iff_lt_one

theorem one_lt_pl_valuation_iff {k : Type} [Field k] (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    1 < (pl o).1.valuation x ↔ 1 < wv o x :=
  (pl_valuation_isEquiv_wv o).one_lt_iff_one_lt

theorem exists_place_over_point : ExistsPlaceOverPoint := by
  intro k _ x
  cases x with
  | some c =>
    refine ⟨pl (some (ue c)), ?_⟩
    show (pl (some (ue c))).1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1
    rw [pl_valuation_lt_one_iff, RatFunc.algebraMap_eq_C, wv_ue_X_sub_C_self]
    exact e1_lt
  | none =>
    refine ⟨pl none, ?_⟩
    show 1 < (pl none).1.valuation RatFunc.X
    rw [one_lt_pl_valuation_iff]
    show 1 < RatFunc.inftyValuation k RatFunc.X
    rw [RatFunc.inftyValuation.X, ← exp_zero, exp_lt_exp]
    norm_num

end HR
end G
end PadicSections
