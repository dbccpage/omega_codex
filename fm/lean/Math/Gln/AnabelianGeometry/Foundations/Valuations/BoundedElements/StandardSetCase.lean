import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.BoundedAnnihilatingPolynomial

noncomputable section

namespace PadicSections.G.MinpolyDegreeBoundAssembly

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.IntegralOfValuationBound PadicSections.G.ValuationBoundedElements PadicSections.G.ValuationBoundedPolynomials PadicSections.G.MinpolyDegreeBoundStatements
open PadicSections.G.IntegralPowerLifting PadicSections.G.FixedElementsCharP PadicSections.G.BoundedAnnihilatingPolynomial Polynomial

theorem standardBoundingSetBound_of_gauss (hC : BoundedUnderConjugation) (hD : BoundedPolynomialTotalDegree) (hF : FixedElementPowerInBase) (hP : PolynomialIsPowerOfMinpoly) (hPr : ExistsPrimitiveMultiple)
    (hG : DGauss) : StandardBoundingSetBound := by
  intro p _ d k _ _ _ E δ
  refine ⟨δ * E, ?_⟩
  rintro t hdeg ⟨y₀, y₁, h0, h01, hw⟩
  have hb0 : Bd p d k E y₀ := fun w => (hw w).1
  have hb1 : Bd p d k E y₁ := fun w => (hw w).2
  obtain ⟨P1, hroot, M, hM, hdegM, hbd⟩ := exists_poly_natDegree_eq_and_bounded hC hF p d k E t y₀ y₁ h0 h01 hb0 hb1
  have hP1 : P1 ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdegM; omega
  obtain ⟨c, s, hcs⟩ := hP p d k t P1 hP1 hroot
  have ht : IsIntegral (MvRatFuncZMod p d) t := Algebra.IsIntegral.isIntegral t
  have hf0 : minpoly (MvRatFuncZMod p d) t ≠ 0 := minpoly.ne_zero ht
  obtain ⟨m, hprim, l, hl0, hml⟩ := hPr p d _ hf0
  have hcoef : ∀ j, ∃ a : Ap p d, algebraMap (Ap p d) (MvRatFuncZMod p d) a = P1.coeff j := by
    intro j
    refine exists_algebraMap_eq_of_bounded (k := k) (E := M * E) _ ?_
    rw [← coeff_map]; exact hbd j
  obtain ⟨Q, hQ⟩ := exists_polynomial_map_eq_of_coeff_mem P1 hcoef
  have hQdeg : ∀ j, (Q.coeff j).totalDegree ≤ M * E := by
    intro j
    apply hD p d k
    have : mvPolynomialToExtensionField p d k (Q.coeff j) = (P1.map (algebraMap (MvRatFuncZMod p d) k)).coeff j := by
      rw [coeff_map, ← hQ, coeff_map]; rfl
    rw [this]; exact hbd j
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [C_0, zero_mul] at hcs; exact hP1 hcs
  have hn : M = s * (minpoly (MvRatFuncZMod p d) t).natDegree := by
    rw [← hdegM, hcs, natDegree_C_mul hc0, natDegree_pow]
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, zero_mul] at hn; omega
    · exact h
  have hrel : Q.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) =
      C (c * (l⁻¹) ^ s) * (m.map (algebraMap (Ap p d) (MvRatFuncZMod p d))) ^ s := by
    rw [hQ, hcs, hml, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hl0, one_pow, mul_one]
  have hB := hG p d m Q (c * (l⁻¹) ^ s) s ((minpoly (MvRatFuncZMod p d) t).natDegree * E) hprim hs
    (mul_ne_zero hc0 (pow_ne_zero _ (inv_ne_zero hl0))) hrel
    (by intro j; rw [← mul_assoc, ← hn]; exact hQdeg j)
  have hmdeg : m.natDegree = (minpoly (MvRatFuncZMod p d) t).natDegree := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)) m, hml,
      natDegree_C_mul hl0]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, Polynomial.map_zero] at hml
    exact (mul_ne_zero (C_ne_zero.mpr hl0) hf0) hml.symm
  · rw [hmdeg]; exact hdeg
  · intro j; exact (hB j).trans (Nat.mul_le_mul_right E hdeg)
  · have : mvPolynomialToExtensionField p d k = (algebraMap (MvRatFuncZMod p d) k).comp (algebraMap (Ap p d) (MvRatFuncZMod p d)) := rfl
    rw [this, ← Polynomial.eval₂_map, hml, ← Polynomial.aeval_def, aeval_mul, aeval_C,
      minpoly.aeval, mul_zero]

end PadicSections.G.MinpolyDegreeBoundAssembly
