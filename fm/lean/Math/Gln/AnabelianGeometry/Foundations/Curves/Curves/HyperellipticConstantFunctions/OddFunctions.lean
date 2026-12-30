import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.NoPoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.InvolutionAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.CountingZeros
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.BranchPlaces

noncomputable section

open Polynomial Classical

namespace PadicSections
namespace K

universe u

theorem push_eq_self_of_branch_place (hUniq : CurvePointPlaceUnique.{u}) {K F : Type u} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (s : B.ConstantPreservingAut₃ K F)
    (hs2 : ∀ z, s.σ (s.σ z) = z) (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    (hx : s.σ C.x = C.x) (hy : s.σ C.y = -C.y) {W : B.HPlace K F} {r : K} (hW : C.IsFirstChartPoint W r 0) :
    B.HPlace.push s W = W := by
  have h1 := at_push_neg_of_involution C s hs2 hc hx hy hW
  rw [neg_zero] at h1
  exact (hUniq K F f g C hs _ W).1 r 0 h1 hW

theorem eq_zero_of_odd_of_inL (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hEx : CurvePointHasPlace.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hDeg1 : HyperellipticPlaceDegreeOne.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) (hDeg0 : HyperellipticPrincipalDegreeZero.{u})
    {K F : Type u} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (s : B.ConstantPreservingAut₃ K F)
    (hs2 : ∀ z, s.σ (s.σ z) = z) (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    (hx : s.σ C.x = C.x) (hy : s.σ C.y = -C.y) {E : B.HDiv K F}
    (hcnt : ∀ Bs : Finset (B.HPlace K F), (∀ W ∈ Bs, ∃ r : K, C.IsFirstChartPoint W r 0) → 2 * g + 1 ≤ Bs.card →
      B.HDiv.deg E < ((Bs.filter fun W => E W = 0).card : ℤ))
    {k : F} (hk : B.InL E k) (hσk : s.σ k = -k) : k = 0 := by
  by_contra hk0
  obtain ⟨Bs, hBc, hBr⟩ := exists_branch_places_card_ge hEx C hs
  obtain ⟨⟨Dk, hDk⟩, -⟩ := hDiv K F f g C hs k hk0
  have hdeg := hDeg0 K F f g C hs k Dk hk0 hDk
  have hU : ∀ V : B.HPlace K F, ∃ t, B.IsUnif V t := exists_isUnif_of_smooth hPt hUnif C hs
  have hle := card_zeros_le_divisor_deg hU (hDeg1 K F f g C hs) hDk hdeg hk (Bs.filter fun W => E W = 0)
    (fun W hW => by
      rw [Finset.mem_filter] at hW
      refine ⟨hW.2, ?_⟩
      obtain ⟨r, hr⟩ := hBr W hW.1
      obtain ⟨t, ht⟩ := hU W
      have hkW := hk W t ht
      rw [hW.2, neg_zero, zpow_zero] at hkW
      exact valuation_lt_one_of_odd_of_fixed_place s hs2 hc hs.2.1 (push_eq_self_of_branch_place hUniq C hs s hs2 hc hx hy hr)
        (hDeg1 K F f g C hs W) ((W.1.valuation_le_one_iff k).1 hkW) hσk)
  have := hcnt Bs hBr hBc
  omega

theorem involution_fixes_of_inL (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hEx : CurvePointHasPlace.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hDeg1 : HyperellipticPlaceDegreeOne.{u}) (hDiv : HyperellipticDivisorExistsUnique.{u}) (hDeg0 : HyperellipticPrincipalDegreeZero.{u})
    {K F : Type u} [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (s : B.ConstantPreservingAut₃ K F)
    (hs2 : ∀ z, s.σ (s.σ z) = z) (hc : ∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c)
    (hx : s.σ C.x = C.x) (hy : s.σ C.y = -C.y) {D E : B.HDiv K F} (hDE : D ≤ E)
    (hDE' : B.HDiv.push s D ≤ E)
    (hcnt : ∀ Bs : Finset (B.HPlace K F), (∀ W ∈ Bs, ∃ r : K, C.IsFirstChartPoint W r 0) → 2 * g + 1 ≤ Bs.card →
      B.HDiv.deg E < ((Bs.filter fun W => E W = 0).card : ℤ))
    {h : F} (hh : B.InL D h) : s.σ h = h := by
  have hk : B.InL E (h - s.σ h) :=
    inL_sub₃ (inL_mono₅ hDE hh) (inL_mono₅ hDE' (inL_push_apply s hh))
  have hσk : s.σ (h - s.σ h) = -(h - s.σ h) := by rw [map_sub, hs2]; ring
  have := eq_zero_of_odd_of_inL hPt hUnif hEx hUniq hDeg1 hDiv hDeg0 C hs s hs2 hc hx hy hcnt hk hσk
  exact (sub_eq_zero.1 this).symm

end K
end PadicSections

end
