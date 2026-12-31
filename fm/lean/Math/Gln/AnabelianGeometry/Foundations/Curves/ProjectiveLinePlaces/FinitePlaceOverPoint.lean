import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.Places
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace PlaceOverPointUniqueness

open B HR ProjectiveLineFamily Polynomial IsDedekindDomain PointPlaceInjectivity

variable {k : Type} [Field k]

theorem sub_C_eq (c : k) : (RatFunc.X - algebraMap k (RatFunc k) c) =
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C c) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]; rfl

open Classical in
theorem o_of (c : k) (o : Option (HeightOneSpectrum k[X]))
    (h : OverPt (some c) (RatFuncValuations.pl o)) :
    ∃ u : HeightOneSpectrum k[X], o = some u ∧ u.asIdeal = Ideal.span {Polynomial.X - Polynomial.C c} := by
  have hX : (RatFunc.X : RatFunc k) ∈ (RatFuncValuations.pl o).1 := by
    have h2 : (RatFuncValuations.pl o).1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 := h
    have : (RatFunc.X : RatFunc k) = (RatFunc.X - algebraMap k (RatFunc k) c) + algebraMap k _ c := by ring
    rw [this]
    exact (RatFuncValuations.pl o).1.add_mem _ _ (((RatFuncValuations.pl o).1.valuation_le_one_iff _).1 h2.le)
      ((RatFuncValuations.pl o).2.1 c)
  have h' := (RatFuncValuations.pl_valuation_isEquiv_wv o).lt_one_iff_lt_one.1 (show (RatFuncValuations.pl o).1.valuation _ < 1 from h)
  cases o with
  | none =>
    exfalso
    have hX' := (RatFuncValuations.pl_valuation_isEquiv_wv none).le_one_iff_le_one.1
      (((RatFuncValuations.pl none).1.valuation_le_one_iff _).2 hX)
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hX'
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hX'
    omega
  | some u =>
    refine ⟨u, rfl, ?_⟩
    change u.valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) c) < 1 at h'
    rw [sub_C_eq, HeightOneSpectrum.valuation_lt_one_iff_mem] at h'
    have hmax : (Ideal.span {(Polynomial.X - Polynomial.C c : k[X])}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C c)
    exact (hmax.eq_of_le u.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h')).symm

theorem uniq_some (c : k) (V V' : HPlace k (RatFunc k)) (h : OverPt (some c) V)
    (h' : OverPt (some c) V') : V = V' := by
  obtain ⟨o, rfl⟩ := RatFuncValuations.pl_surjective₃ V
  obtain ⟨o', rfl⟩ := RatFuncValuations.pl_surjective₃ V'
  obtain ⟨u, rfl, hu⟩ := o_of c o h
  obtain ⟨u', rfl, hu'⟩ := o_of c o' h'
  have : u = u' := HeightOneSpectrum.ext (hu.trans hu'.symm)
  rw [this]

theorem uniq (x : Option k) (V V' : HPlace k (RatFunc k)) (h : OverPt x V) (h' : OverPt x V')
    (hfin : x ≠ none) : V = V' := by
  obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.1 hfin
  exact uniq_some c V V' h h'

theorem exists_over [IsAlgClosed k] (V : HPlace k (RatFunc k)) (hX : (RatFunc.X : RatFunc k) ∈ V.1) :
    ∃ c : k, OverPt (some c) V :=
  PlaceZerosFinite.res_exists (RatFuncLinearPrimes.isFunField) V hX

end PlaceOverPointUniqueness
end G
end PadicSections
