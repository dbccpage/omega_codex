import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DivisorAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.PolynomialSpaceDimension

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticFunctionBounds

open RiemannRochSubspace₂ HyperellipticPlacesAtInfinity HyperellipticFunctionSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem one_le_zpow (V : PadicSections.B.HPlace K F) {t : F} (ht : PadicSections.B.IsUnif V t) {k : ℤ} (hk : k ≤ 0) :
    1 ≤ V.1.valuation t ^ k := by
  have h := zpow_le_zpow_right_of_le_one₀ (unif_val_pos V ht) ht.1.le hk
  simpa using h

theorem phi_le (hPt : PlaceAtSomeChartPoint.{u}) (hOn : PlacePointOnCurve.{u}) (hUn : HyperellipticUniformizers.{u}) [IsAlgClosed K] {g : ℕ}
    (Cu : KCurve K F f) (hs : KSmooth f g) {z : F} {DQ : PadicSections.B.HDiv K F}
    (hDQ : PadicSections.B.IsDivOf K F z⁻¹ DQ) (M : PadicSections.B.HDiv K F) (hM0 : ∀ V, 0 ≤ M V) (m r : ℕ)
    (hm : m = r + (g + 1))
    (hMinf : ∀ V w, Cu.IsSecondChartPoint g V 0 w → ((m * ee w : ℕ) : ℤ) ≤ M V) :
    LinearMap.range (phi Cu z⁻¹ (m + 1) (r + 1)) ≤ RiemannRochSpace₃ (M - DQ) := by
  rintro h ⟨p, rfl⟩ V t ht
  have hA : (p.1 : K[X]).natDegree ≤ m := natDeg_le p.1.2
  have hB : (p.2 : K[X]).natDegree ≤ r := natDeg_le p.2.2
  have ht0 := unif_val_pos V ht
  have key : V.1.valuation (aeval Cu.x (p.1 : K[X]) + aeval Cu.x (p.2 : K[X]) * Cu.y) ≤
      V.1.valuation t ^ (-(M V)) := by
    rcases hPt K F f g Cu hs V with ⟨a, b, hab⟩ | ⟨w, hw⟩
    · obtain ⟨hx, hy⟩ := fin_int Cu V hab
      have h1 := HyperellipticPolynomialBound.val_aeval_le V Cu.x le_rfl hx (p.1 : K[X]) _ le_rfl
      have h2 := HyperellipticPolynomialBound.val_aeval_le V Cu.x le_rfl hx (p.2 : K[X]) _ le_rfl
      rw [one_pow] at h1 h2
      refine ((V.1.valuation.map_add _ _).trans (max_le h1 ?_)).trans
        (one_le_zpow V ht (by linarith [hM0 V]))
      rw [map_mul]
      exact mul_le_one' h2 hy
    · have hR1 : (1 : V.1.ValueGroup) ≤ V.1.valuation t ^ (-((ee w : ℕ) : ℤ)) :=
        one_le_zpow V ht (by omega)
      have hx := inf_x hOn hUn Cu hs V hw ht
      have h1 := HyperellipticPolynomialBound.val_aeval_le V Cu.x hR1 hx (p.1 : K[X]) m hA
      have h2 := HyperellipticPolynomialBound.val_aeval_le V Cu.x hR1 hx (p.2 : K[X]) r hB
      have hy : V.1.valuation Cu.y ≤ (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ (g + 1) :=
        (inf_y Cu g V hw).trans (pow_le_pow_left₀ zero_le hx _)
      have h3 : V.1.valuation (aeval Cu.x (p.2 : K[X]) * Cu.y) ≤
          (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ m := by
        have e : (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ m =
            (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ r *
              (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ (g + 1) := by
          rw [← pow_add, hm]
        rw [map_mul, e]
        exact mul_le_mul' h2 hy
      have h4 : (V.1.valuation t ^ (-((ee w : ℕ) : ℤ))) ^ m ≤ V.1.valuation t ^ (-(M V)) := by
        rw [← zpow_natCast, ← zpow_mul]
        apply zpow_le_zpow_right_of_le_one₀ ht0 ht.1.le
        have := hMinf V w hw
        push_cast at this ⊢
        linarith
      exact (V.1.valuation.map_add _ _).trans (max_le (h1.trans h4) (h3.trans h4))
  show V.1.valuation (phi Cu z⁻¹ (m + 1) (r + 1) p) ≤ V.1.valuation t ^ (-((M - DQ) V))
  rw [phi_apply, map_mul, hDQ V t ht, Finsupp.sub_apply,
    show -(M V - DQ V) = -(M V) + DQ V by ring, zpow_add₀ (ne_of_gt ht0)]
  exact mul_le_mul_left key _

theorem P_fin (Cu : KCurve K F f) (V : PadicSections.B.HPlace K F) {a b : K} (hab : Cu.IsFirstChartPoint V a b) (P : K[X]) :
    V.1.valuation (aeval Cu.x P) ≤ 1 := by
  have h := HyperellipticPolynomialBound.val_aeval_le V Cu.x le_rfl (fin_int Cu V hab).1 P _ le_rfl
  rwa [one_pow] at h

theorem P_pos {ι : Type u} (Cu : KCurve K F f) (S : Finset ι) (a : ι → K) (n : ι → ℕ) {i : ι}
    (hi : i ∈ S) (V : PadicSections.B.HPlace K F) {b : K} (hab : Cu.IsFirstChartPoint V (a i) b) {t : F}
    (ht : PadicSections.B.IsUnif V t) :
    V.1.valuation (aeval Cu.x (Pp S a n)) ≤ V.1.valuation t ^ ((n i : ℕ) : ℤ) := by
  obtain ⟨R, hR⟩ := pow_dvd_linearFactorProd S a n hi
  rw [hR, map_mul, map_mul, map_pow, map_pow, zpow_natCast]
  have h1 : V.1.valuation (aeval Cu.x (X - Polynomial.C (a i))) ≤ V.1.valuation t := by
    have : aeval Cu.x (X - Polynomial.C (a i)) = Cu.x - algebraMap K F (a i) := by simp
    rw [this]
    exact ht.2 _ hab.1
  calc V.1.valuation (aeval Cu.x (X - Polynomial.C (a i))) ^ n i * V.1.valuation (aeval Cu.x R)
      ≤ V.1.valuation t ^ n i * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le h1 _) (P_fin Cu V hab R)
    _ = V.1.valuation t ^ n i := mul_one _

theorem P_inf (hOn : PlacePointOnCurve.{u}) (hUn : HyperellipticUniformizers.{u}) [IsAlgClosed K] {g : ℕ} (Cu : KCurve K F f)
    (hs : KSmooth f g) (V : PadicSections.B.HPlace K F) {w : K} (hw : Cu.IsSecondChartPoint g V 0 w) {t : F}
    (ht : PadicSections.B.IsUnif V t) (P : K[X]) (s : ℕ) (hP : P.natDegree ≤ s) :
    V.1.valuation (aeval Cu.x P) ≤ V.1.valuation t ^ (-(((ee w * s : ℕ)) : ℤ)) := by
  have hR1 : (1 : V.1.ValueGroup) ≤ V.1.valuation t ^ (-((ee w : ℕ) : ℤ)) :=
    one_le_zpow V ht (by omega)
  have h := HyperellipticPolynomialBound.val_aeval_le V Cu.x hR1 (inf_x hOn hUn Cu hs V hw ht) P s hP
  rw [← zpow_natCast, ← zpow_mul] at h
  convert h using 2
  push_cast
  ring

end HyperellipticFunctionBounds
end K
end PadicSections

end
