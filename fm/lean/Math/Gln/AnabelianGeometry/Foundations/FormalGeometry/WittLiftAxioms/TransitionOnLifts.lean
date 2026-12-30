import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.TransitionOnPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxRedB

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl GeoOfAxRedA Classical

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) (κ : ℕ) (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)

theorem inj [CharP k p] (π : ConstructionWittRing om q →+* k) (hπ : ∀ a, π (tk om q a) = a) (hκ : 1 ≤ κ) :
    Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _) := by
  intro x hx y hy hxy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
  unfold TruncatedWittModel.red at hxy
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hxy
  obtain ⟨w, hw⟩ := hxy
  have h := congrArg π hw
  rw [map_sub, map_mul, map_pow, map_natCast, hπ, hπ, CharP.cast_eq_zero, zero_pow (by omega),
    zero_mul, sub_eq_zero] at h
  rw [h]

theorem r_Eik (hr : RedSpec om q κ Fs Fb r)
    (hinj : Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _)) :
    r (Eik om q (κ + 1) Fs Fb) = Eik om q κ Fs Fb := by
  have e1 : ∀ j, AdjoinRoot.of (LevelPolynomialLift om q j Fs Fb)
      (algebraMap _ (A0k om q j Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q j Fs, (X - C a))) * Eik om q j Fs Fb = 1 := by
    intro j
    unfold Eik
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h1 := congrArg r (e1 (κ + 1))
  rw [map_mul, map_one, r_E om q Fs Fb κ r hr hinj] at h1
  have h2 := e1 κ
  linear_combination (-(r (Eik om q (κ + 1) Fs Fb))) * h2 + Eik om q κ Fs Fb * h1

theorem transition_liftedMvPolynomial (hr : RedSpec om q κ Fs Fb r)
    (hinj : Set.InjOn (TruncatedWittModel.red (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ) (TeichmullerLiftedPoints om q (κ + 1) Fs : Set _))
    (P : MvPolynomial (Fin 3) k) : r (hk om q (κ + 1) Fs Fb P) = hk om q κ Fs Fb P := by
  unfold hk
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr.1]
  have hy : r (yk om q (κ + 1) Fs Fb) = yk om q κ Fs Fb := hr.2.1
  have ht : r (levelAdjoinedRoot om q (κ + 1) Fs Fb) = levelAdjoinedRoot om q κ Fs Fb := hr.2.2
  rw [hy, ht, r_Eik om q Fs Fb κ r hr hinj]
  rfl

end

end GeoOfAxRedB
end G
end PadicSections
