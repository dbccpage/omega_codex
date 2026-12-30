import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.FiniteSupport
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.FunctionRepresentation

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem div_poly [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hUniq : CurvePointPlaceUnique.{u})
    (C : KCurve K F f) (g : ℕ) (hsm : KSmooth f g) {r : K[X]} (hr : aeval C.x r ≠ 0) :
    ∃ D : B.HDiv K F, B.IsDivOf K F (aeval C.x r) D := by
  have e : aeval C.x r = aeval C.x r + aeval C.x (0 : K[X]) * C.y := by simp
  rw [e] at hr ⊢
  exact div_s hPt hUnif hUniq C g hsm hr

theorem div_full [IsAlgClosed K] (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hUniq : CurvePointPlaceUnique.{u})
    (C : KCurve K F f) (g : ℕ) (hsm : KSmooth f g) {h : F} (h0 : h ≠ 0) :
    ∃ D : B.HDiv K F, B.IsDivOf K F h D := by
  have hf := hsm.2.2.1
  have hd : 1 ≤ f.natDegree := by rcases hsm.2.2.2 with h | h <;> omega
  obtain ⟨p, q, r, hr, rfl⟩ := rep C hf hd h
  have hs : aeval C.x p + aeval C.x q * C.y ≠ 0 := fun hs => h0 (by rw [hs, zero_div])
  obtain ⟨Ds, hDs⟩ := div_s hPt hUnif hUniq C g hsm hs
  obtain ⟨Dr, hDr⟩ := div_poly hPt hUnif hUniq C g hsm hr
  exact ⟨Ds + -Dr, by rw [div_eq_mul_inv]; exact div_mul hDs (div_inv hDr)⟩

end HyperellipticPrincipalDivisors

universe u

theorem hyperellipticDivisorExistsUnique_of (hPt : PlaceAtSomeChartPoint.{u}) (hUnif : HyperellipticUniformizers.{u}) (hUniq : CurvePointPlaceUnique.{u}) :
    HyperellipticDivisorExistsUnique.{u} := by
  intro K F _ _ _ _ f g C hsm h h0
  exact ⟨HyperellipticPrincipalDivisors.div_full hPt hUnif hUniq C g hsm h0,
    fun D D' hD hD' => HyperellipticPrincipalDivisors.div_unique (HyperellipticPrincipalDivisors.unif_ex hPt hUnif C g hsm) hD hD'⟩

end K
end PadicSections
