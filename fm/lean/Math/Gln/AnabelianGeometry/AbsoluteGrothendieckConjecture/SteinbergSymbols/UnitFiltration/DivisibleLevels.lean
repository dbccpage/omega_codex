import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.UnitFiltration.FrobeniusSurjective
namespace AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}

theorem powerClass_mem_unitFiltration_one (B : Base p K ρ e ζ) (x : K) (hx : ‖x‖ = 1) : cl p x ∈ U p K ρ 1 := by
  obtain ⟨z, -, hxz⟩ := residue_frobenius_surjective_of_isCompact B.odd B.normp B.cpt x hx.le
  have hy : ‖z ^ p‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - z ^ p))
      (by rw [norm_neg, hx]; exact hxz.ne')
    rw [show x + -(x - z ^ p) = z ^ p by ring, norm_neg, hx] at h
    rw [h]; exact max_eq_left hxz.le
  have hy0 : z ^ p ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  have ht : ‖(z ^ p - x) / z ^ p‖ ≤ ρ ^ (0 + 1) := by
    refine norm_le_of_lt_nat B ?_
    rw [norm_div, hy, div_one, norm_sub_rev, pow_zero]; exact hxz
  have e1 : x = z ^ p * (1 - (z ^ p - x) / z ^ p) := by field_simp; ring
  rw [e1, cl_mul hy0 (one_sub_ne (ht.trans_lt (by simpa using B.lt))), cl_pow_self, zero_add]
  exact cl_mem_U ht

theorem unitFiltration_le_succ_of_dvd (B : Base p K ρ e ζ) (a : ℕ) (ha : 0 < a) (hae : a < p * e) (hpa : p ∣ a) :
    U p K ρ a ≤ U p K ρ (a + 1) := by
  unfold U
  rw [AddSubgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  show cl p (1 - x) ∈ U p K ρ (a + 1)
  obtain ⟨a', rfl⟩ := hpa
  obtain ⟨π, hπ⟩ := B.unif
  have hπ0 : π ≠ 0 := by rintro rfl; rw [norm_zero] at hπ; exact B.pos.ne hπ
  have hρa : 0 < ρ ^ (p * a') := pow_pos B.pos _
  have hπa : ‖π ^ (p * a')‖ = ρ ^ (p * a') := by rw [norm_pow, hπ]
  have hπa0 : π ^ (p * a') ≠ 0 := pow_ne_zero _ hπ0
  have hu : ‖x / π ^ (p * a')‖ ≤ 1 := by rw [norm_div, hπa, div_le_one hρa]; exact hx
  obtain ⟨z, hz, huz⟩ := residue_frobenius_surjective_of_isCompact B.odd B.normp B.cpt _ hu
  have huz' : ‖x / π ^ (p * a') - z ^ p‖ ≤ ρ ^ (0 + 1) := norm_le_of_lt_nat B (by rwa [pow_zero])
  have ha' : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hy : ‖z * π ^ a'‖ ≤ ρ ^ a' := by
    rw [norm_mul, norm_pow, hπ]
    calc ‖z‖ * ρ ^ a' ≤ 1 * ρ ^ a' := mul_le_mul_of_nonneg_right hz (pow_nonneg B.pos.le _)
      _ = _ := one_mul _
  have hy1 : ‖z * π ^ a'‖ < 1 := hy.trans_lt (pow_lt_one₀ B.pos.le B.lt ha'.ne')
  have hexp : p * a' + 1 ≤ e * (p - 1) + a' := by
    have h1 : a' < e := Nat.lt_of_mul_lt_mul_left hae
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
    rw [hk, show k + 1 + 1 - 1 = k + 1 by omega]
    nlinarith
  have hM : ‖(1 + -(z * π ^ a')) ^ p - 1 ^ p - (-(z * π ^ a')) ^ p‖ ≤ ρ ^ (p * a' + 1) := by
    refine (norm_add_pow_prime_sub_sub_le (p := p) (by simp) (by rw [norm_neg]; exact hy1.le)).trans ?_
    rw [norm_one, one_mul, norm_neg, norm_prime_eq_pow_of_base B]
    calc ρ ^ (e * (p - 1)) * ‖z * π ^ a'‖ ≤ ρ ^ (e * (p - 1)) * ρ ^ a' :=
          mul_le_mul_of_nonneg_left hy (pow_nonneg B.pos.le _)
      _ = ρ ^ (e * (p - 1) + a') := (pow_add _ _ _).symm
      _ ≤ ρ ^ (p * a' + 1) := pow_le_pow_of_le_one B.pos.le B.lt.le hexp
  have hX : ‖x - (z * π ^ a') ^ p‖ ≤ ρ ^ (p * a' + 1) := by
    have e2 : x - (z * π ^ a') ^ p = (x / π ^ (p * a') - z ^ p) * π ^ (p * a') := by
      rw [mul_pow, ← pow_mul, mul_comm a' p, sub_mul, div_mul_cancel₀ _ hπa0]
    rw [e2, norm_mul, hπa, pow_succ, mul_comm (ρ ^ (p * a')) ρ]
    exact mul_le_mul_of_nonneg_right (by simpa using huz') hρa.le
  have hodd : (-(z * π ^ a')) ^ p = -(z * π ^ a') ^ p := Odd.neg_pow (odd_p B.odd) _
  have e3 : (1 - z * π ^ a') ^ p - (1 - x) =
      ((1 + -(z * π ^ a')) ^ p - 1 ^ p - (-(z * π ^ a')) ^ p) + (x - (z * π ^ a') ^ p) := by
    rw [hodd]; ring
  have hD : ‖(1 - z * π ^ a') ^ p - (1 - x)‖ ≤ ρ ^ (p * a' + 1) := by
    rw [e3]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hM hX)
  have hn : ‖(1 - z * π ^ a') ^ p‖ = 1 := by rw [norm_pow, norm_one_sub hy1, one_pow]
  have hne : (1 - z * π ^ a') ^ p ≠ 0 := pow_ne_zero _ (one_sub_ne hy1)
  have hw : ‖((1 - z * π ^ a') ^ p - (1 - x)) / (1 - z * π ^ a') ^ p‖ ≤ ρ ^ (p * a' + 1) := by
    rw [norm_div, hn, div_one]; exact hD
  have hwl : ‖((1 - z * π ^ a') ^ p - (1 - x)) / (1 - z * π ^ a') ^ p‖ < 1 :=
    hw.trans_lt (pow_lt_one₀ B.pos.le B.lt (by omega))
  have e4 : 1 - x = (1 - z * π ^ a') ^ p * (1 - ((1 - z * π ^ a') ^ p - (1 - x)) / (1 - z * π ^ a') ^ p) := by
    field_simp; ring
  rw [e4, cl_mul hne (one_sub_ne hwl), cl_pow_self, zero_add]
  exact cl_mem_U hw

end
end AbsoluteGrothendieck.LocalSteinbergForms.FiltrationPartA
