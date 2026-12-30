import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem isDivOf_inv₁₆ {K F : Type u} [Field K] [Field F] [Algebra K F] {h : F}
    {D : PadicSections.B.HDiv K F} (hD : PadicSections.B.IsDivOf K F h D) : PadicSections.B.IsDivOf K F h⁻¹ (-D) :=
  fun V t ht => by rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]

theorem divisor_deg_eq_sum_of_deg_one₂ {K F : Type u} [Field K] [Field F] [Algebra K F]
    (h1 : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (D : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg D = D.sum fun _ n => n := by
  unfold PadicSections.B.HDiv.deg
  apply Finsupp.sum_congr
  intro V _
  simp [h1 V]

theorem divisor_eq_zero_of_nonneg_of_sum_eq_zero {K F : Type u} [Field K] [Field F] [Algebra K F] {E : PadicSections.B.HDiv K F}
    (hE : ∀ W, 0 ≤ E W) (hs : (E.sum fun _ n => n) = 0) : E = 0 := by
  ext W
  by_contra hW
  have hmem : W ∈ E.support := Finsupp.mem_support_iff.2 hW
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hE i)).1 hs W hmem
  exact hW this

theorem aeval_add_mul_y_ne_zero_of_isUnit_coeff {R : Type*} [CommRing R] {K F : Type u} [Field K] [Field F] [Algebra K F]
    (φ : R →+* K) (f : K[X]) (g : ℕ) (C : KCurve K F f) (hsm : KSmooth f g)
    (hInd : OneAndYLinearIndependent.{u}) (p q : R[X]) (hu : ∃ i, IsUnit (p.coeff i) ∨ IsUnit (q.coeff i)) :
    aeval C.x (p.map φ) + aeval C.x (q.map φ) * C.y ≠ 0 := by
  intro h0
  obtain ⟨hp, hq⟩ := hInd K F f g C hsm _ _ h0
  obtain ⟨i, hi | hi⟩ := hu
  · have e := congrArg (fun P => P.coeff i) hp
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at e
    have := hi.map φ
    rw [e] at this
    exact not_isUnit_zero this
  · have e := congrArg (fun P => P.coeff i) hq
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at e
    have := hi.map φ
    rw [e] at this
    exact not_isUnit_zero this

end K
end PadicSections

end
