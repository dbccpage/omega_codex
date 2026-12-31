import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.PlaceDegrees
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

open Classical

namespace PadicSections
namespace G

open B Polynomial IsDedekindDomain WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree

variable {k : Type} [Field k]

theorem ratFunc_X_eq_algebraMap : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) X :=
  (RatFunc.algebraMap_X).symm

theorem isUnif_inv_X_of_one_lt_valuation (V : HPlace k (RatFunc k)) (h : 1 < V.1.valuation RatFunc.X) :
    IsUnif V (RatFunc.X : RatFunc k)⁻¹ := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  cases o with
  | none =>
    rw [isUnif_iff, ← one_div]
    exact RatFunc.inftyValuation.X_inv k
  | some u =>
    exfalso
    have h1 : wv (some u) (RatFunc.X : RatFunc k) ≤ 1 := by
      rw [ratFunc_X_eq_algebraMap]; exact wv_some_polynomial_le_one u _
    have h2 := ((pl_valuation_isEquiv_wv (some u)).le_one_iff_le_one).2 h1
    exact absurd h (not_lt.2 h2)

theorem exists_isUnif_X_sub_of_valuation_le_one [IsAlgClosed k] (V : HPlace k (RatFunc k))
    (h : V.1.valuation RatFunc.X ≤ 1) :
    ∃ a : k, IsUnif V (RatFunc.X - algebraMap k (RatFunc k) a) := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  cases o with
  | none =>
    exfalso
    have h2 := ((pl_valuation_isEquiv_wv (none : Option (HeightOneSpectrum k[X]))).le_one_iff_le_one).1 h
    have h3 : wv (none : Option (HeightOneSpectrum k[X])) (RatFunc.X : RatFunc k) = exp 1 :=
      RatFunc.inftyValuation.X k
    rw [h3] at h2
    exact absurd h2 (not_le.2 (by rw [← exp_zero, exp_lt_exp]; norm_num))
  | some u =>
    have hK := ratFunc_isFunField k
    have hdeg1 := (PadicSections.V.CBaseT_base k (RatFunc k) hK).2.2.2.2.2.1 (pl (some u))
    rw [deg_some] at hdeg1
    have hdeg0 : (gn u).degree ≠ 0 := by
      rw [degree_eq_natDegree (primeGenerator_ne_zero u), hdeg1]; simp
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (gn u) hdeg0
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot).2 ha
    have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact primeGenerator_ne_zero u hq
    have hnd : q.natDegree = 0 := by
      have := congrArg natDegree hq
      rw [natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C, hdeg1] at this
      omega
    have hqu : IsUnit q := by
      rw [eq_C_of_natDegree_eq_zero hnd] at hq0 ⊢
      exact isUnit_C.2 (Ne.isUnit (fun h0 => hq0 (by rw [h0, C_0])))
    have hspan : Ideal.span {X - C a} = u.asIdeal := by
      rw [← span_primeGenerator_eq_asIdeal u, hq]
      exact (Ideal.span_singleton_mul_right_unit hqu _).symm
    refine ⟨a, (isUnif_iff (some u) _).2 ?_⟩
    have e : RatFunc.X - algebraMap k (RatFunc k) a = algebraMap k[X] (RatFunc k) (X - C a) := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; rfl
    rw [e]
    show u.valuation (RatFunc k) _ = _
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_singleton u (X_sub_C_ne_zero a) hspan.symm]

end G
end PadicSections
