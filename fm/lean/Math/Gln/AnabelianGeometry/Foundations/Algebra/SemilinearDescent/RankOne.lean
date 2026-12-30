import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.FlatBaseChange

namespace PadicSections
namespace G
namespace Hzk

theorem one_le_frobenius_exponent {A C : Type} [CommRing A] [CommRing C] [Algebra A C] (t : A) (R : ℕ)
    (hM : (Ideal.span {algebraMap A C t}).IsMaximal) (si0 : C →ₐ[A] C)
    (hsi : ∀ x, si0 x - x ^ R ∈ Ideal.span {algebraMap A C t}) : 1 ≤ R := by
  rcases Nat.eq_zero_or_pos R with h | h
  · exfalso
    have h0 := hsi 0
    rw [h, map_zero, pow_zero, zero_sub] at h0
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using (Ideal.neg_mem_iff _).mpr h0))
  · exact h

theorem mem_ideal_pow_of_semilinear_eq {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C]
    (t : A) (κ R : ℕ) (htk : t ^ κ = 0)
    (hA : ∀ e < κ, ∀ b : A, t ^ e * b = 0 → b ∈ Ideal.span {t})
    (hM : (Ideal.span {algebraMap A C t}).IsMaximal)
    (hfix : ∀ x : C, x ^ R - x ∈ Ideal.span {algebraMap A C t} →
      ∃ a : A, x - algebraMap A C a ∈ Ideal.span {algebraMap A C t})
    (si0 : C →ₐ[A] C) (hsi : ∀ x, si0 x - x ^ R ∈ Ideal.span {algebraMap A C t})
    (g' h : Cˣ) (hgh : h = g' ∨ ∀ z : C,
      (h : C) * ((g')⁻¹ : Cˣ) - z ^ (R - 1) ∉ Ideal.span {algebraMap A C t})
    (ζ : C) (e : ℕ) (hz : (g' : C) * si0 ζ - h * ζ ∈ Ideal.span {algebraMap A C t ^ e}) :
    ∃ a : A, ζ - algebraMap A C a ∈ Ideal.span {algebraMap A C t ^ e} ∧ (a ≠ 0 → g' = h) := by
  have hR := one_le_frobenius_exponent t R hM si0 hsi
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hgh
  set π := algebraMap A C t with hπ
  have hπk : π ^ κ = 0 := by rw [hπ, ← map_pow, htk, map_zero]
  have hσπ : si0 π = π := si0.commutes t
  induction e with
  | zero => exact ⟨0, by simp, fun h0 => absurd rfl h0⟩
  | succ e ih =>
    have hz' : (g' : C) * si0 ζ - h * ζ ∈ Ideal.span {π ^ e} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (Nat.le_succ e)) hz
    obtain ⟨a, ha, hcl⟩ := ih hz'
    obtain ⟨ζ', hζ'⟩ := Ideal.mem_span_singleton'.mp ha
    by_cases hek : κ ≤ e
    · refine ⟨a, ?_, hcl⟩
      have : π ^ e = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hek
        rw [pow_add, hπk, zero_mul]
      rw [← hζ', this, mul_zero]
      exact Ideal.zero_mem _
    push Not at hek
    have hga : ((g' : C) - h) * algebraMap A C a = 0 := by
      by_cases h0 : a = 0
      · rw [h0, map_zero, mul_zero]
      · rw [hcl h0, sub_self, zero_mul]
    have hζe : ζ = algebraMap A C a + ζ' * π ^ e := by rw [hζ']; ring
    have hexp : (g' : C) * si0 ζ - h * ζ =
        ((g' : C) - h) * algebraMap A C a + π ^ e * ((g' : C) * si0 ζ' - h * ζ') := by
      rw [hζe, map_add, map_mul, map_pow, hσπ, si0.commutes]
      ring
    rw [hexp, hga, zero_add] at hz
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hz
    have hu : π ^ e * ((g' : C) * si0 ζ' - h * ζ' - d * π) = 0 := by
      rw [mul_sub, ← hd]; ring
    have hu' := mem_span_of_pow_mul_eq_zero_of_flat t e (hA e hek) _ hu
    have hu2 : (g' : C) * si0 ζ' - h * ζ' ∈ Ideal.span {π} := by
      have := Ideal.add_mem _ hu' (Ideal.mul_mem_left _ d (Ideal.mem_span_singleton_self π))
      simpa using this
    have hu3 : (g' : C) * ζ' ^ (R' + 1) - h * ζ' ∈ Ideal.span {π} := by
      have := Ideal.sub_mem _ hu2 (Ideal.mul_mem_left _ (g' : C) (hsi ζ'))
      have e1 : (g' : C) * si0 ζ' - h * ζ' - (g' : C) * (si0 ζ' - ζ' ^ (R' + 1)) =
        (g' : C) * ζ' ^ (R' + 1) - h * ζ' := by ring
      rwa [e1] at this
    by_cases hzp : ζ' ∈ Ideal.span {π}
    · refine ⟨a, ?_, hcl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hzp
      rw [← hζ']
      exact Ideal.mem_span_singleton'.mpr ⟨c, by ring⟩
    · have hunit := isUnit_of_notMem_span_nilpotent_maximal hM ⟨κ, hπk⟩ hzp
      obtain ⟨v, hv⟩ := hunit.exists_right_inv
      have hg1 : (g' : C) * ((g')⁻¹ : Cˣ) = 1 := Units.mul_inv g'
      have hhg : h = g' := by
        rcases hgh with hh | hh
        · exact hh
        · exfalso
          apply hh ζ'
          have e2 : (h : C) * ((g')⁻¹ : Cˣ) - ζ' ^ R' =
              (-(((g')⁻¹ : Cˣ) : C) * v) * ((g' : C) * ζ' ^ (R' + 1) - h * ζ') := by
            linear_combination (ζ' ^ R' * v * ζ') * hg1 + (ζ' ^ R' - h * (((g')⁻¹ : Cˣ) : C)) * hv
          rw [e2]
          exact Ideal.mul_mem_left _ _ hu3
      have hfx : ζ' ^ (R' + 1) - ζ' ∈ Ideal.span {π} := by
        have := Ideal.mul_mem_left _ (((g')⁻¹ : Cˣ) : C) hu3
        rw [hhg] at this
        have e3 : (((g')⁻¹ : Cˣ) : C) * ((g' : C) * ζ' ^ (R' + 1) - g' * ζ') = ζ' ^ (R' + 1) - ζ' := by
          linear_combination (ζ' ^ (R' + 1) - ζ') * (Units.inv_mul g')
        rwa [e3] at this
      obtain ⟨b, hb⟩ := hfix ζ' hfx
      refine ⟨a + t ^ e * b, ?_, fun _ => hhg.symm⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
      refine Ideal.mem_span_singleton'.mpr ⟨c, ?_⟩
      have e4 : ζ - algebraMap A C (a + t ^ e * b) = π ^ e * (ζ' - algebraMap A C b) := by
        rw [map_add, map_mul, map_pow, ← hπ, hζe]; ring
      rw [e4, ← hc]; ring

end Hzk
end G
end PadicSections
