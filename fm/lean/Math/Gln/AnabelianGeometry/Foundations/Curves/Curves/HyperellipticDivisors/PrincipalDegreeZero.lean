import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.PolynomialDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.ExistenceUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.Involution

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem deg_s [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hEx : CurvePointHasPlace.{u}) (hUnif : HyperellipticUniformizers.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g : ℕ)
    (hsm : KSmooth f g) {p q : K[X]} (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    ∃ D : B.HDiv K F, B.IsDivOf K F (aeval C.x p + aeval C.x q * C.y) D ∧
      B.HDiv.deg D = 0 := by
  have hf := hsm.2.2.1
  have hd : 1 ≤ f.natDegree := by rcases hsm.2.2.2 with h | h <;> omega
  obtain ⟨σ, hK, hx, hy, -⟩ := exists_hyperellipticInvolution C hf (by omega)
  obtain ⟨Ds, hDs⟩ := div_s hPt hUnif hUniq C g hsm hs
  have hsig : σ.σ (aeval C.x p + aeval C.x q * C.y) = aeval C.x p - aeval C.x q * C.y := by
    rw [map_add, map_mul, sigma_aeval σ.σ hK, sigma_aeval σ.σ hK, hx, hy]; ring
  have hP := div_push σ hDs
  rw [hsig] at hP
  have hN : p ^ 2 - q ^ 2 * f ≠ 0 := fun h0 => norm_ne_zero C hf hd hs (by rw [h0, map_zero])
  obtain ⟨DN, hDN, hdN⟩ := exists_isDivOf_aeval_deg_zero hPt hEx hUnif hUniq hD1 C g hsm _ _ rfl hN
  have hm := div_mul hDs hP
  rw [norm_eq] at hm
  have e := div_unique (unif_ex hPt hUnif C g hsm) hm hDN
  have hdeg := congrArg B.HDiv.deg e
  rw [deg_add, deg_push hD1, hdN] at hdeg
  exact ⟨Ds, hDs, by omega⟩

theorem deg0_full [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hEx : CurvePointHasPlace.{u}) (hUnif : HyperellipticUniformizers.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hD1 : ∀ V : B.HPlace K F, V.deg = 1) (C : KCurve K F f) (g : ℕ)
    (hsm : KSmooth f g) {h : F} (h0 : h ≠ 0) {D : B.HDiv K F} (hD : B.IsDivOf K F h D) :
    B.HDiv.deg D = 0 := by
  have hf := hsm.2.2.1
  have hd : 1 ≤ f.natDegree := by rcases hsm.2.2.2 with h | h <;> omega
  obtain ⟨p, q, r, hr, rfl⟩ := rep C hf hd h
  have hs : aeval C.x p + aeval C.x q * C.y ≠ 0 := fun hs => h0 (by rw [hs, zero_div])
  obtain ⟨Ds, hDs, hds⟩ := deg_s hPt hEx hUnif hUniq hD1 C g hsm hs
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (map_zero _)
  obtain ⟨Dr, hDr, hdr⟩ := exists_isDivOf_aeval_deg_zero hPt hEx hUnif hUniq hD1 C g hsm _ r rfl hr0
  have hq : B.IsDivOf K F ((aeval C.x p + aeval C.x q * C.y) / aeval C.x r) (Ds + -Dr) := by
    rw [div_eq_mul_inv]; exact div_mul hDs (div_inv hDr)
  rw [div_unique (unif_ex hPt hUnif C g hsm) hD hq, deg_add, deg_neg, hds, hdr]; rfl

end HyperellipticPrincipalDivisors

universe u

theorem hyperellipticPrincipalDegreeZero_of (hPt : PlaceAtSomeChartPoint.{u}) (hEx : CurvePointHasPlace.{u}) (hUnif : HyperellipticUniformizers.{u})
    (hUniq : CurvePointPlaceUnique.{u}) (hDeg1 : HyperellipticPlaceDegreeOne.{u}) : HyperellipticPrincipalDegreeZero.{u} := by
  intro K F _ _ _ _ f g C hsm h D h0 hD
  exact HyperellipticPrincipalDivisors.deg0_full hPt hEx hUnif hUniq (hDeg1 K F f g C hsm) C g hsm h0 hD

end K
end PadicSections
