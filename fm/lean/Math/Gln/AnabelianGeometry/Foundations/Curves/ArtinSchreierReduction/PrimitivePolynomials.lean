import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.EvaluationKernel

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_bivariateEval_eq_natDegree_lt {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {p : ℕ} (hp : 1 < p) (f : Polynomial w) {z y : Y}
    (heq : y ^ p - y = BivariateEval ((algebraMap K Y).comp w.subtype) z y (C f))
    (P : Polynomial (Polynomial K)) : ∃ R : Polynomial (Polynomial K), R.natDegree < p ∧
      BivariateEval (algebraMap K Y) z y R = BivariateEval (algebraMap K Y) z y P := by
  set Φ := (ArtinSchreierPolyOverRing p f).map (Polynomial.mapRingHom w.subtype) with hΦ
  have hm0 := artinSchreierPolyOverRing_monic hp f
  have hm : Φ.Monic := hm0.map _
  have hd : Φ.natDegree = p := by
    rw [hΦ, hm0.natDegree_map]
    exact natDegree_artinSchreierPolyOverRing hp f
  have hev : BivariateEval (algebraMap K Y) z y Φ = 0 := by
    rw [hΦ, bivariateEval_map]; exact bivariateEval_artinSchreierPolyOverRing_eq_zero _ f heq
  have hne : Φ ≠ 1 := by
    intro h; rw [h, natDegree_one] at hd; omega
  refine ⟨P %ₘ Φ, ?_, ?_⟩
  · have := natDegree_modByMonic_lt P hm hne; omega
  · have e1 := congrArg (BivariateEval (algebraMap K Y) z y) (modByMonic_add_div P Φ)
    rw [map_add, map_mul, hev, zero_mul, add_zero] at e1
    exact e1


theorem exists_integral_scaling_coeff_eq_one {K : Type} [Field K] (w : ValuationSubring K)
    (R : Polynomial (Polynomial K)) (hR : R ≠ 0) :
    ∃ (c : K) (P' : Polynomial (Polynomial w)), c ≠ 0 ∧
      P'.map (Polynomial.mapRingHom w.subtype) = C (C c⁻¹) * R ∧
      ∃ i j, (P'.coeff i).coeff j = 1 := by
  classical
  set T : Finset K := R.support.biUnion
    (fun i => (R.coeff i).support.image (fun j => (R.coeff i).coeff j)) with hTdef
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := nonempty_support_iff.2 hR
    have hi' : R.coeff i ≠ 0 := mem_support_iff.1 hi
    obtain ⟨j, hj⟩ := nonempty_support_iff.2 hi'
    exact ⟨_, Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩⟩
  obtain ⟨c, hcT, hmax⟩ := T.exists_max_image (fun x => w.valuation x) hT
  obtain ⟨i0, hi0, hc⟩ := Finset.mem_biUnion.1 hcT
  obtain ⟨j0, hj0, hcj⟩ := Finset.mem_image.1 hc
  have hc0 : c ≠ 0 := by rw [← hcj]; exact mem_support_iff.1 hj0
  have hbound : ∀ i j, w.valuation ((R.coeff i).coeff j) ≤ w.valuation c := by
    intro i j
    by_cases h : (R.coeff i).coeff j = 0
    · rw [h, map_zero]; exact zero_le
    · apply hmax
      have hi : i ∈ R.support := by
        rw [mem_support_iff]; intro h'; rw [h'] at h; simp at h
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨j, mem_support_iff.2 h, rfl⟩⟩
  have hv : 0 < w.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc0)
  have hmemw : ∀ i j, c⁻¹ * (R.coeff i).coeff j ∈ w := by
    intro i j
    rw [← w.valuation_le_one_iff, mul_comm, ← div_eq_mul_inv, map_div₀, div_le_one₀ hv]
    exact hbound i j
  have hlift : C (C c⁻¹) * R ∈ Polynomial.lifts (Polynomial.mapRingHom w.subtype) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    have : C c⁻¹ * R.coeff n ∈ Polynomial.lifts w.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro m
      rw [coeff_C_mul]
      exact ⟨⟨_, hmemw n m⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).1 this
    exact ⟨q, by rw [Polynomial.coe_mapRingHom]; exact hq⟩
  obtain ⟨P', hP'⟩ := (Polynomial.lifts_iff_set_range _).1 hlift
  refine ⟨c, P', hc0, ?_, i0, j0, ?_⟩
  · exact hP'
  · apply Subtype.ext
    have := congrArg (fun Q => (Q.coeff i0).coeff j0) hP'
    simp only [coeff_map, coeff_C_mul, Polynomial.coe_mapRingHom] at this
    rw [hcj, inv_mul_cancel₀ hc0] at this
    simpa using this


theorem artinSchreier_eval_eq_const_mul_primitive {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
    {p : ℕ} (hp : 1 < p) (f : Polynomial w) {z y : Y} {z₀ y₀ : Y₀}
    (heq : y ^ p - y = BivariateEval ((algebraMap K Y).comp w.subtype) z y (C f))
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
  obtain ⟨R', hR'd, hR'e⟩ := exists_bivariateEval_eq_natDegree_lt w hp f heq R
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
