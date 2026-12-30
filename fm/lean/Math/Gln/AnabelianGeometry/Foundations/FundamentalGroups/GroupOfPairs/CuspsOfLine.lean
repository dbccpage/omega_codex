import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.PlaceOfPointInjective
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncGenusZero RatFuncLinearPrimes

variable {k : Type} [Field k] {n : ℕ}

def lineCuspPlace (a : Fin n → Option k) : Fin n → HPlace k (RatFunc k) :=
  fun i => pl (pointToPlace (a i))

theorem overPt_lineCuspPlace (a : Fin n → Option k) (i : Fin n) : OverPt (a i) (lineCuspPlace a i) :=
  (overPt_iff_eq_pointToPlace (a i) _).2 rfl

theorem eq_lineCuspPlace_of_overPt (a : Fin n → Option k) {i : Fin n} {V : HPlace k (RatFunc k)}
    (hV : OverPt (a i) V) : V = lineCuspPlace a i := by
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  rw [(overPt_iff_eq_pointToPlace (a i) o).1 hV]
  rfl

theorem singleton_lineCuspPlace (a : Fin n → Option k) (i : Fin n) :
    ({lineCuspPlace a i} : Set (HPlace k (RatFunc k))) = {V | OverPt (a i) V} := by
  ext V
  simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro rfl; exact overPt_lineCuspPlace a i
  · exact eq_lineCuspPlace_of_overPt a

theorem range_lineCuspPlace (a : Fin n → Option k) : Set.range (lineCuspPlace a) = ptS a := by
  ext V
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, overPt_lineCuspPlace a i⟩
  · rintro ⟨i, hi⟩; exact ⟨i, (eq_lineCuspPlace_of_overPt a hi).symm⟩

theorem lineCuspPlace_injective (a : Fin n → Option k) (ha : Function.Injective a) :
    Function.Injective (lineCuspPlace a) := by
  intro i j h
  apply ha
  have h1 := overPt_lineCuspPlace a i
  rw [h] at h1
  exact PointPlaceInjectivity.overPt_unique h1 (overPt_lineCuspPlace a j)

theorem isHyperbolicCurveData_lineCuspPlace (hn : 3 ≤ n) (a : Fin n → Option k) (ha : PtNorm a) :
    IsHyperbolicCurveData k (RatFunc k) (AlgebraicClosure (RatFunc k)) 0 (lineCuspPlace a) := by
  refine ⟨ratFunc_isFunField k, by simpa using (RatFuncGenusZero.isGenus (k := k)), lineCuspPlace_injective a ha.1,
    by rw [range_lineCuspPlace]; exact towerHypothesis_cuspPlaces_of_ptNorm hn a ha, inferInstance, inferInstance⟩

end HR
end G
end PadicSections
