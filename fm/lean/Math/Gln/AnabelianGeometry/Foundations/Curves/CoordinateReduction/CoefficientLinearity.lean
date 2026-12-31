import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem curve_valuation_const_le_one (V : C.CurvePlace₂) (b : Ω) : V.1.valuation (algebraMap Ω C.F b) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 b)

theorem curve_valuation_algebraMap_eq_one (V : C.CurvePlace₂) {b : Ω} (hb : b ≠ 0) :
    V.1.valuation (algebraMap Ω C.F b) = 1 := by
  apply le_antisymm (curve_valuation_const_le_one V b)
  have h1 := curve_valuation_const_le_one V b⁻¹
  have h2 : V.1.valuation (algebraMap Ω C.F b) * V.1.valuation (algebraMap Ω C.F b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb, map_one, map_one]
  by_contra hlt
  push Not at hlt
  have h3 := mul_lt_one_of_lt_of_le hlt h1
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem valuation_sub_placeValue_lt_one₅ (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {f : C.F}
    (hf : f ∈ V.1) : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  have hex := exists_valuation_sub_algebraMap_lt_one_of_isUnif hc ht hf
  unfold Cv.vl
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem ne_zero_of_isUnif₁₀ (V : C.CurvePlace₂) {t : C.F} (ht : B.IsUnif V t) : t ≠ 0 := by
  intro h
  exact B.Voc_unif_ne_zero V ht (by rw [h, map_zero])

theorem isExp_algebraMap (V : C.CurvePlace₂) (t : C.F) (b : Ω) :
    C.IsExp V t (algebraMap Ω C.F b) (fun i => if i = 0 then b else 0) := by
  refine ⟨0, fun i hi => if_neg (by omega), fun N => ?_⟩
  have : (∑ i ∈ Finset.Icc (-(N : ℤ)) 0,
      algebraMap Ω C.F (if i = 0 then b else 0) * t ^ (-i)) = algebraMap Ω C.F b := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro i _ hi; rw [if_neg hi, map_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) h0
  rw [this, sub_self, map_zero]
  exact zero_le

theorem isExp_uniformizer_mul {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {f : C.F} {a : ℤ → Ω}
    (ha : C.IsExp V t f a) : C.IsExp V t (t * f) (fun i => a (i + 1)) := by
  obtain ⟨M, hM, hN⟩ := ha
  have ht0 := ne_zero_of_isUnif₁₀ V ht
  have hv0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  refine ⟨M - 1, fun i hi => hM _ (by omega), fun N => ?_⟩
  have hsum : ∀ lo : ℤ, (∑ i ∈ Finset.Icc lo (M - 1), algebraMap Ω C.F (a (i + 1)) * t ^ (-i)) =
      t * ∑ i ∈ Finset.Icc (lo + 1) M, algebraMap Ω C.F (a i) * t ^ (-i) := by
    intro lo
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i _; show i + 1 - 1 = i; ring
    · intro i _; show i - 1 + 1 = i; ring
    · intro i _
      rw [show -i = 1 + -(i + 1) by ring, zpow_add₀ ht0, zpow_one]
      ring
  rw [hsum, ← mul_sub, map_mul]
  rcases N with _ | n
  ·
    have h0 := hN 0
    simp only [Nat.cast_zero, neg_zero, zero_add, zpow_one] at h0 ⊢
    have hsplit : (∑ i ∈ Finset.Icc (0 : ℤ) M, algebraMap Ω C.F (a i) * t ^ (-i)) =
        algebraMap Ω C.F (a 0) + ∑ i ∈ Finset.Icc (1 : ℤ) M, algebraMap Ω C.F (a i) * t ^ (-i) := by
      by_cases hM0 : 0 ≤ M
      · rw [← Finset.insert_Icc_add_one_left_eq_Icc hM0, Finset.sum_insert (by simp)]
        simp
      · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), hM 0 (by omega)]
        simp
    have hle : V.1.valuation (f - ∑ i ∈ Finset.Icc (1 : ℤ) M, algebraMap Ω C.F (a i) * t ^ (-i)) ≤ 1 := by
      have : f - ∑ i ∈ Finset.Icc (1 : ℤ) M, algebraMap Ω C.F (a i) * t ^ (-i) =
          (f - ∑ i ∈ Finset.Icc (0 : ℤ) M, algebraMap Ω C.F (a i) * t ^ (-i)) + algebraMap Ω C.F (a 0) := by
        rw [hsplit]; ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le (h0.trans ht.1.le) (curve_valuation_const_le_one V _))
    calc V.1.valuation t * V.1.valuation (f - _) ≤ V.1.valuation t * 1 := by gcongr
      _ = V.1.valuation t := mul_one _
  · have h1 := hN n
    have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    rw [e]
    calc V.1.valuation t * V.1.valuation (f - _) ≤ V.1.valuation t * V.1.valuation t ^ ((n : ℤ) + 1) := by
          gcongr
      _ = V.1.valuation t ^ (((n + 1 : ℕ) : ℤ) + 1) := by
          rw [← zpow_one_add₀ hv0]; congr 1; push_cast; ring

theorem laurentCoeff_uniformizer_mul (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (f : C.F) (j : ℤ) :
    C.cf V t j (t * f) = C.cf V t (j + 1) f := by
  obtain ⟨a, ha, -⟩ := (hc V t ht).1 f
  rw [laurentCoeff_eq_of_isExp hc ht (isExp_uniformizer_mul ht ha) j, laurentCoeff_eq_of_isExp hc ht ha]

theorem laurentCoeff_algebraMap (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (b : Ω) (j : ℤ) :
    C.cf V t j (algebraMap Ω C.F b) = if j = 0 then b else 0 :=
  laurentCoeff_eq_of_isExp hc ht (isExp_algebraMap V t b) j

theorem laurentCoeff_add (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (f f' : C.F) (j : ℤ) :
    C.cf V t j (f + f') = C.cf V t j f + C.cf V t j f' := by
  have h := (hc V t ht).2.1 j 1 f f'
  simpa using h

end Cv

end PadicSections.G.ThetaVarieties
