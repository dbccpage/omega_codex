import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.LimitIsomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FinitePlaceOverPoint
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPlaceUniqueness

open B HR ProjectiveLineFamily Polynomial IsDedekindDomain TowerTransport₂

section Pt
variable {k : Type} [Field k]

theorem uniq_none (V V' : HPlace k (RatFunc k)) (h : OverPt none V) (h' : OverPt none V') :
    V = V' := by
  have key : ∀ o : Option (HeightOneSpectrum k[X]), OverPt (none : Option k) (RatFuncValuations.pl o) → o = none := by
    intro o ho
    cases o with
    | none => rfl
    | some u =>
      exfalso
      have h1 : (RatFuncValuations.pl (some u)).1.valuation RatFunc.X ≤ 1 := by
        rw [(RatFuncValuations.pl_valuation_isEquiv_wv (some u)).le_one_iff_le_one]
        change u.valuation (RatFunc k) RatFunc.X ≤ 1
        rw [← RatFunc.algebraMap_X]
        exact u.valuation_le_one _
      exact absurd ho (not_lt.2 h1)
  obtain ⟨o, rfl⟩ := RatFuncValuations.pl_surjective₃ V
  obtain ⟨o', rfl⟩ := RatFuncValuations.pl_surjective₃ V'
  rw [key o h, key o' h']

theorem uniq_pt (x : Option k) (V V' : HPlace k (RatFunc k)) (h : OverPt x V) (h' : OverPt x V') :
    V = V' := by
  cases x with
  | none => exact uniq_none V V' h h'
  | some c => exact PlaceOverPointUniqueness.uniq_some c V V' h h'

theorem range_placeOverPoint {n : ℕ} {a : Fin n → Option k} (hP : ∀ c, ∃ V : HPlace k (RatFunc k), OverPt (a c) V) :
    Set.range (fun c => placeOverPoint (a c) (hP c)) = ptS a := by
  ext V
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, PointPlaceInjectivity.placeOverPoint_over _ _⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, uniq_pt _ _ _ (PointPlaceInjectivity.placeOverPoint_over _ _) hi⟩

theorem tPl_placeOverPoint (θ : k ≃+* k) (x : Option k) (hx : ∃ V : HPlace k (RatFunc k), OverPt x V)
    (hy : ∃ V : HPlace k (RatFunc k), OverPt (x.map θ) V) :
    RatFuncPlaceTransport.tPl θ (placeOverPoint x hx) = placeOverPoint (x.map θ) hy :=
  uniq_pt _ _ _ (RatFuncPlaceTransport.tPl_over θ (PointPlaceInjectivity.placeOverPoint_over x hx)) (PointPlaceInjectivity.placeOverPoint_over _ hy)

theorem plC_tPl (θ : k ≃+* k) (V : HPlace k (RatFunc k)) :
    PlacesCorrespond (RatFuncPlaceTransport.tT θ) V (RatFuncPlaceTransport.tPl θ V) := fun x => by
  change x ∈ V.1 ↔ (RatFuncPlaceTransport.tT θ) x ∈ V.1.comap (RatFuncPlaceTransport.tT θ).symm.toRingHom
  rw [ValuationSubring.mem_comap]
  simp

end Pt

end GenusZeroPlaceUniqueness
end G
end PadicSections
