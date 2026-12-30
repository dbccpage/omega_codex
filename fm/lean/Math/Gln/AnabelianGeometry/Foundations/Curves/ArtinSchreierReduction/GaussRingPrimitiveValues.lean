import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.PrimitivePolynomials

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem monicCurve_ker {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
    {p : ℕ} (hp : 0 < p) (Φ : Polynomial (Polynomial w)) (hm : Φ.Monic) (hd : Φ.natDegree = p)
    {z y : Y} {z₀ y₀ : Y₀} (hz : Transcendental K z)
    (hdeg : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (hΦ : BivariateEval ((algebraMap K Y).comp w.subtype) z y Φ = 0)
    (hΦ₀ : BivariateEval
      ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp (IsLocalRing.residue w)) z₀ y₀ Φ = 0)
    (P : Polynomial (Polynomial w))
    (h0 : BivariateEval ((algebraMap K Y).comp w.subtype) z y P = 0) :
    BivariateEval ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp
      (IsLocalRing.residue w)) z₀ y₀ P = 0 := by
  have hne : Φ ≠ 1 := by intro h; rw [h, natDegree_one] at hd; omega
  have hdec := modByMonic_add_div P Φ
  have hr0 : BivariateEval ((algebraMap K Y).comp w.subtype) z y (P %ₘ Φ) = 0 := by
    have e1 := congrArg (BivariateEval ((algebraMap K Y).comp w.subtype) z y) hdec
    rw [map_add, map_mul, hΦ, zero_mul, add_zero, h0] at e1
    exact e1
  have hlt : (P %ₘ Φ).natDegree < p := by
    have := natDegree_modByMonic_lt P hm hne; omega
  have hmap : (P %ₘ Φ).map (Polynomial.mapRingHom w.subtype) = 0 := by
    apply eq_zero_of_bivariateEval_eq_zero_of_degree_lt hz hdeg hp hgen
    · exact lt_of_le_of_lt (natDegree_map_le) hlt
    · rw [bivariateEval_map]; exact hr0
  have hinj : Function.Injective (Polynomial.mapRingHom w.subtype) :=
    Polynomial.map_injective _ (Subtype.val_injective)
  have hr : P %ₘ Φ = 0 := by
    apply Polynomial.map_injective _ hinj
    rw [hmap, Polynomial.map_zero]
  rw [← hdec, hr, zero_add, map_mul, hΦ₀, zero_mul]

theorem exists_natDegree_lt_bivariateEval_eq {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {p : ℕ} (hp : 0 < p) (Φ : Polynomial (Polynomial w)) (hm0 : Φ.Monic)
    (hd0 : Φ.natDegree = p) {z y : Y}
    (hΦ : BivariateEval ((algebraMap K Y).comp w.subtype) z y Φ = 0)
    (P : Polynomial (Polynomial K)) : ∃ R : Polynomial (Polynomial K), R.natDegree < p ∧
      BivariateEval (algebraMap K Y) z y R = BivariateEval (algebraMap K Y) z y P := by
  set Φ' := Φ.map (Polynomial.mapRingHom w.subtype) with hΦ'
  have hm : Φ'.Monic := hm0.map _
  have hd : Φ'.natDegree = p := by rw [hΦ', hm0.natDegree_map]; exact hd0
  have hev : BivariateEval (algebraMap K Y) z y Φ' = 0 := by
    rw [hΦ', bivariateEval_map]; exact hΦ
  have hne : Φ' ≠ 1 := by
    intro h; rw [h, natDegree_one] at hd; omega
  refine ⟨P %ₘ Φ', ?_, ?_⟩
  · have := natDegree_modByMonic_lt P hm hne; omega
  · have e1 := congrArg (BivariateEval (algebraMap K Y) z y) (modByMonic_add_div P Φ')
    rw [map_add, map_mul, hev, zero_mul, add_zero] at e1
    exact e1

theorem monicCurve_eval_eq_const_mul_primitive {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
    {p : ℕ} (hp : 0 < p) (Φ : Polynomial (Polynomial w)) (hm : Φ.Monic) (hd : Φ.natDegree = p)
    {z y : Y} {z₀ y₀ : Y₀}
    (hΦ : BivariateEval ((algebraMap K Y).comp w.subtype) z y Φ = 0)
    (hz₀ : Transcendental (IsLocalRing.ResidueField w) z₀)
    (hdeg₀ : Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField w)
      ({z₀} : Set Y₀)) Y₀ = p)
    (hgen₀ : ∀ a : Y₀, a ∈ IntermediateField.adjoin (IsLocalRing.ResidueField w) ({z₀, y₀} : Set Y₀))
    (R : Polynomial (Polynomial K)) (hR : BivariateEval (algebraMap K Y) z y R ≠ 0) :
    ∃ (c : K) (P : Polynomial (Polynomial w)), c ≠ 0 ∧
      BivariateEval ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp (IsLocalRing.residue w))
        z₀ y₀ P ≠ 0 ∧
      BivariateEval (algebraMap K Y) z y R =
        algebraMap K Y c * BivariateEval ((algebraMap K Y).comp w.subtype) z y P := by
  obtain ⟨R', hR'd, hR'e⟩ := exists_natDegree_lt_bivariateEval_eq w hp Φ hm hd hΦ R
  have hR'0 : R' ≠ 0 := by rintro rfl; apply hR; rw [← hR'e, map_zero]
  obtain ⟨c, P, hc0, hPm, i0, j0, h1⟩ := exists_integral_scaling_coeff_eq_one w R' hR'0
  refine ⟨c, P, hc0, ?_, ?_⟩
  · intro h0
    set Q₀ := P.map (Polynomial.mapRingHom (IsLocalRing.residue w)) with hQ₀
    have hdg : Q₀.natDegree < p := by
      calc Q₀.natDegree ≤ P.natDegree := natDegree_map_le
        _ = (P.map (Polynomial.mapRingHom w.subtype)).natDegree :=
          (natDegree_map_eq_of_injective (Polynomial.map_injective _ Subtype.val_injective) P).symm
        _ = (C (C c⁻¹) * R').natDegree := by rw [hPm]
        _ ≤ R'.natDegree := natDegree_C_mul_le _ _
        _ < p := hR'd
    have hQ0 : Q₀ = 0 := by
      apply eq_zero_of_bivariateEval_eq_zero_of_degree_lt hz₀ hdeg₀ (by omega) hgen₀ Q₀ hdg
      rw [hQ₀, bivariateEval_map]; exact h0
    have := congrArg (fun Q => (Q.coeff i0).coeff j0) hQ0
    simp [hQ₀, coeff_map, h1] at this
  · rw [← hR'e]
    have e2 : BivariateEval (algebraMap K Y) z y R' = algebraMap K Y c *
        BivariateEval (algebraMap K Y) z y (C (C c⁻¹) * R') := by
      rw [map_mul, bivariateEval_CC, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one,
        one_mul]
    rw [e2, ← hPm, bivariateEval_map]

end G
end PadicSections
