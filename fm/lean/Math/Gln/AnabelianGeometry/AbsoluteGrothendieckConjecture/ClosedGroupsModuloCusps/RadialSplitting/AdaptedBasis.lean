import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.AdaptedBasis

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
  {w : Fin R → Fin R → PowerSeries CC} {d : Fin R → PowerSeries CC}

theorem e1_norm (hc : holomorphicClosureProperties β) (hL3 : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y)
    (hH : ∀ v, d ⬝ᵥ ThetaConnection T v = X * derivative (R := CC) (d ⬝ᵥ v)) (hδ : ∃ v, d ⬝ᵥ v ≠ 0) (hdh : ∀ i, Hol β (d i)) (hs : Split p β T x w) :
    ∃ x' w' i0, Split p β T x' w' ∧ x' i0 = 0 ∧ d ⬝ᵥ w' i0 = X ∧ ∀ i, i ≠ i0 → d ⬝ᵥ w' i = 0 := by
  classical
  obtain ⟨hT, hC, hw, A1, A2, hA, h1, h2⟩ := hs
  choose c hcc using fun i => show ∃ c : CC, d ⬝ᵥ w i = C c * X * es (x i) from eigensectionClass_odeFirst (by
    rw [← hH, ← smul_eq_mul, ← dotProduct_smul]
    congr 1
    exact funext (hw i).2)
  have hE : ∀ i, c i ≠ 0 → ∃ a, x i = β a := fun i hi => by
    obtain ⟨a, ha⟩ := hL3 (x i) (C (c i) * X) (mul_ne_zero (by simpa using hi) X_ne_zero)
      ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (hol_X hc.zero))
      (by rw [mul_comm, ← hcc]; exact (holomorphicSubring hc).sum_mem fun r _ => (holomorphicSubring hc).mul_mem (hdh r) ((hw i).1 r))
    exact ⟨a, by rw [ha, zero_add]⟩
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨r, hr⟩ := hδ
    have h3 : (X : PowerSeries CC) • r = ∑ i, (A2 *ᵥ r) i • w i := by
      rw [← mulVec_w, mulVec_mulVec, ← h2, smul_mulVec, one_mulVec]
    have h4 := congrArg (d ⬝ᵥ ·) h3
    simp only [dotProduct_smul, dotProduct_sum, hcc, hn, map_zero, zero_mul, smul_zero, Finset.sum_const_zero] at h4
    exact hr ((smul_eq_zero.mp h4).resolve_left X_ne_zero)
  obtain ⟨a0, ha0⟩ := hE i0 hi0
  let u : Fin R → PowerSeries CC := (C (c i0)⁻¹ : PowerSeries CC) • es (β (-a0)) • w i0
  have hCs : ∀ (t : CC) (v : Fin R → PowerSeries CC), (C t : PowerSeries CC) • v = t • v := fun t v => by
    funext r
    simp [smul_eq_C_mul]
  have hu : IsEig β T 0 u := by
    have h3 := isEig_es_smul hc (hw i0) (-a0)
    rw [show x i0 + β (-a0) = 0 by rw [ha0, hc.neg, add_neg_cancel]] at h3
    show u ∈ eigensectionSubmodule₃ hc T 0
    simp only [u, hCs]
    exact (eigensectionSubmodule₃ hc T 0).smul_mem _ h3
  have hdu : d ⬝ᵥ u = X := by
    simp only [u, dotProduct_smul, smul_eq_mul, hcc, hc.neg, ← ha0]
    have e1 : es (-x i0) * es (x i0) = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
    have e2 : (C (c i0)⁻¹ : PowerSeries CC) * C (c i0) = 1 := by rw [← map_mul, inv_mul_cancel₀ hi0, map_one]
    linear_combination (C (c i0)⁻¹ * C (c i0) * X) * e1 + X * e2
  let g : Fin R → PowerSeries CC := fun i => C (c i) * es (x i)
  have hg : ∀ i, Hol β (g i) ∧ IsEig β T (x i) (g i • u) := fun i => by
    by_cases hi : c i = 0
    · simp only [g, hi, map_zero, zero_mul, zero_smul]
      exact ⟨(holomorphicSubring hc).zero_mem, (eigensectionSubmodule₃ hc T (x i)).zero_mem⟩
    · obtain ⟨a, ha⟩ := hE i hi
      have h3 := isEig_es_smul hc hu a
      rw [zero_add, ← ha] at h3
      refine ⟨(holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (ha ▸ eigensection_hol_es a), ?_⟩
      show _ ∈ eigensectionSubmodule₃ hc T (x i)
      simp only [g, mul_smul, hCs]
      exact (eigensectionSubmodule₃ hc T (x i)).smul_mem _ h3
  let w' : Fin R → Fin R → PowerSeries CC := fun i => if i = i0 then u else w i - g i • u
  let B : Matrix (Fin R) (Fin R) (PowerSeries CC) := fun l i => if l = i0 then g i else if l = i then 1 else 0
  have hw0 : w i0 = g i0 • u := by
    simp only [u, g, smul_smul, hc.neg, ← ha0]
    have e1 : es (-x i0) * es (x i0) = 1 := by rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
    have e2 : (C (c i0)⁻¹ : PowerSeries CC) * C (c i0) = 1 := by rw [← map_mul, inv_mul_cancel₀ hi0, map_one]
    rw [show C (c i0) * es (x i0) * (C (c i0)⁻¹ * es (-x i0)) = 1 by
      linear_combination (C (c i0)⁻¹ * C (c i0)) * e1 + e2, one_smul]
  have hB : (Matrix.of w)ᵀ = (Matrix.of w')ᵀ * B := by
    ext r i : 2
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    by_cases hi : i = i0
    · rw [Finset.sum_eq_zero fun l hl => by simp [B, hi, (Finset.mem_erase.mp hl).1]]
      simp [B, w', hi, hw0, mul_comm]
    · rw [Finset.sum_eq_single i (fun l hl hli => by simp [B, hli, (Finset.mem_erase.mp hl).1])
        (fun hl => absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) hl)]
      simp [B, w', hi, mul_comm]
  have hBh : ∀ l i, B l i ∈ holomorphicSubring hc := fun l i => by
    simp only [B]
    split_ifs
    · exact (hg i).1
    · exact (holomorphicSubring hc).one_mem
    · exact (holomorphicSubring hc).zero_mem
  refine ⟨fun i => if i = i0 then 0 else x i, w', i0, ⟨hT, hC, fun i => ?_, B * A1, B * A2, fun i j => ⟨?_, ?_⟩,
    by rw [← Matrix.mul_assoc, ← hB, h1], by rw [← Matrix.mul_assoc, ← hB, h2]⟩, by simp, by simp [w', hdu],
    fun i hi => ?_⟩
  · by_cases hi : i = i0
    · simpa [w', hi] using hu
    · simp only [w', if_neg hi]
      exact (eigensectionSubmodule₃ hc T (x i)).sub_mem (hw i) (hg i).2
  · exact show ∑ l, B i l * A1 l j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun l _ => (holomorphicSubring hc).mul_mem (hBh i l) (hA l j).1
  · exact show ∑ l, B i l * A2 l j ∈ holomorphicSubring hc from
      (holomorphicSubring hc).sum_mem fun l _ => (holomorphicSubring hc).mul_mem (hBh i l) (hA l j).2
  · simp only [w', if_neg hi, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdu, hcc, g]
    ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
