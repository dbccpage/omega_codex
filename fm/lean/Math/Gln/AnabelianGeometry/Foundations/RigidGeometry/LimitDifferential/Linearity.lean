import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LimitDifferential.Defs
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

theorem exists_nat_norm_padic_sub_le_inv_pow {l : ℕ} [Fact l.Prime] (c : ℚ_[l]) (hc : ‖c‖ ≤ 1) (n : ℕ) :
    ∃ m : ℕ, ‖c - m‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
  refine ⟨PadicInt.appr ⟨c, hc⟩ n, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (PadicInt.appr_spec n ⟨c, hc⟩)
  have e : c - (PadicInt.appr ⟨c, hc⟩ n : ℚ_[l]) = ((⟨c, hc⟩ - (PadicInt.appr ⟨c, hc⟩ n : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    push_cast; rfl
  rw [e, PadicInt.padic_norm_e_of_padicInt]
  simpa [zpow_neg, zpow_natCast] using h

section D
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
  (C : PolarGapLaurentChart D ℂ_[l] K)
include C

theorem eq_zero_of_mem_filtration_zero (hN1 : N1) (g : C.toCe.Q) (hg : g ∈ C.toCe.G 0) : g = 0 := by
  obtain ⟨w, -, -, hw0, rfl⟩ := (((hN1 K C.toCe).2.2 0 le_rfl).1 g).mp hg
  rw [norm_le_zero_iff.mp hw0, add_zero, unitClass_one_eq_zero C]

theorem levelComponent_nsmul (z : C.toCe.Z l) (m n : ℕ) : C.toCe.at (m • z) n = m • C.toCe.at z n := rfl


theorem limitLogDeriv_smul (hN1 : N1) (hL1 : L1) (hL3 : L3) [Module ℚ_[l] (C.toCe.Z l)] (hMd : C.toCe.IsFilteredModule l)
    (z : C.toCe.Z l) (hz : C.toCe.at z 0 = 0) (c : ℚ_[l]) (hc : ‖c‖ ≤ 1) :
    C.toCe.at (c • z) 0 = 0 ∧ LimitLogDeriv C (c • z) = C.c (algebraMap ℚ_[l] ℂ_[l] c) * LimitLogDeriv C z := by
  have h0 : ∀ d : ℚ_[l], ‖d‖ ≤ 1 → C.toCe.at (d • z) 0 = 0 := fun d hd =>
    eq_zero_of_mem_filtration_zero C hN1 _ (hMd d z 0 0 hd (by rw [hz]; exact zero_mem _))
  have := C.um.1
  have hcz := h0 c hc
  refine ⟨hcz, isLogDerivLimit_unique C hN1 _ hcz _ _ (isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 _ hcz)
    (isLogDerivLimit_of_exists_levelDatum C hN1 hL1 hL3 _ _ fun n => ?_)⟩
  obtain ⟨m, hm⟩ := exists_nat_norm_padic_sub_le_inv_pow c hc n
  obtain ⟨u, x, y, hd⟩ := exists_levelDatum C hN1 z hz n
  have ha := isLogDerivLimit_limitLogDeriv C hN1 hL1 hL3 z hz n u x y hd
  obtain ⟨hx, hy, hu, ux, uy, hcl, he⟩ := hd
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  set d : ℚ_[l] := ((l : ℚ_[l]) ^ n)⁻¹ * (c - m) with hdd
  have hdn : ‖d‖ ≤ 1 := by
    rw [hdd, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
    calc (l : ℝ) ^ n * ‖c - m‖ ≤ (l : ℝ) ^ n * ((l : ℝ) ^ n)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero))
  have hsplit : c • z = m • z + (l ^ n) • (d • z) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l] m z, ← Nat.cast_smul_eq_nsmul ℚ_[l] (l ^ n) (d • z), smul_smul, ← add_smul]
    congr 1
    rw [hdd]; push_cast; field_simp; ring
  have hat : C.toCe.at (c • z) n = m • C.toCe.at z n := by
    rw [hsplit, levelComponent_add, levelComponent_nsmul, levelComponent_nsmul]
    have h2 := prime_pow_smul_level_add C (d • z) 0 n
    rw [zero_add] at h2
    rw [h2, h0 d hdn, add_zero]
  refine ⟨u ^ m, x ^ m, y ^ m, ⟨pow_mem hx m, pow_mem hy m, oneUnit_pow₂ C u hu m, oneUnit_pow₂ C x ux m,
    oneUnit_pow₂ C y uy m, ?_, ?_⟩, ?_⟩
  · rw [hat, hcl, unit_class_pow C hN1 u (isUnit_of_oneUnit₂ C u hu) m]
  · rw [← pow_mul, mul_comm, pow_mul, he, mul_pow]
  rw [laurentLogarithmicDerivative_pow C hL1 x (isUnit_of_oneUnit₂ C x ux) m]
  have han := norm_limitLogDeriv_le_one C hN1 hL1 hL3 z hz
  have hm1 : ‖(m : ℚ_[l])‖ ≤ 1 := by
    have e : ((m : ℤ) : ℚ_[l]) = m := by push_cast; rfl
    rw [← e]; exact Padic.norm_int_le_one _
  have hmK : ‖(m : K)‖ ≤ 1 := by
    rw [← map_natCast C.c, ← map_natCast (algebraMap ℚ_[l] ℂ_[l])]
    exact (norm_laurent_const_le₂ C _).trans (by rw [norm_algebraMap']; exact hm1)
  have hcm : ‖(m : K) - C.c (algebraMap ℚ_[l] ℂ_[l] c)‖ ≤ ((l : ℝ) ^ n)⁻¹ := by
    rw [← map_natCast C.c, ← map_sub, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), ← map_sub]
    exact (norm_laurent_const_le₂ C _).trans (by rw [norm_algebraMap', norm_sub_rev]; exact hm)
  have e : (m : K) * LaurentLogarithmicDerivative C x - C.c (algebraMap ℚ_[l] ℂ_[l] c) * LimitLogDeriv C z =
      (m : K) * (LaurentLogarithmicDerivative C x - LimitLogDeriv C z) + ((m : K) - C.c (algebraMap ℚ_[l] ℂ_[l] c)) * LimitLogDeriv C z := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc _ ≤ ‖(m : K)‖ * ‖LaurentLogarithmicDerivative C x - LimitLogDeriv C z‖ := norm_mul_le _ _
      _ ≤ 1 * ((l : ℝ) ^ n)⁻¹ := by gcongr
      _ = _ := one_mul _
  · calc _ ≤ ‖(m : K) - C.c (algebraMap ℚ_[l] ℂ_[l] c)‖ * ‖LimitLogDeriv C z‖ := norm_mul_le _ _
      _ ≤ ((l : ℝ) ^ n)⁻¹ * 1 := by gcongr
      _ = _ := mul_one _

end D
end PadicSections.G.LocalCurveModels
