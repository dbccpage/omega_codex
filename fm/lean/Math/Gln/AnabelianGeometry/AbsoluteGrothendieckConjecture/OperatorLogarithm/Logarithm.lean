import Mathlib

namespace AbsoluteGrothendieck

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]

theorem norm_natCast_eq_one_of_coprime {p : ℕ} (hp1 : 1 < p) (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) {u : ℕ}
    (hu : Nat.Coprime u p) : ‖(u : 𝕜)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one 𝕜 u) ?_
  have h := Nat.gcd_eq_gcd_ab u p
  rw [Nat.Coprime.gcd_eq_one hu] at h
  have h' : (1 : 𝕜) = (u : 𝕜) * ((Nat.gcdA u p : ℤ) : 𝕜) + (p : 𝕜) * ((Nat.gcdB u p : ℤ) : 𝕜) := by
    have := congrArg (fun z : ℤ => (z : 𝕜)) h
    push_cast at this
    exact this
  have hle := IsUltrametricDist.norm_add_le_max ((u : 𝕜) * ((Nat.gcdA u p : ℤ) : 𝕜))
    ((p : 𝕜) * ((Nat.gcdB u p : ℤ) : 𝕜))
  rw [← h', norm_one, norm_mul, norm_mul, hpn] at hle
  have ha := IsUltrametricDist.norm_intCast_le_one 𝕜 (Nat.gcdA u p)
  have hb := IsUltrametricDist.norm_intCast_le_one 𝕜 (Nat.gcdB u p)
  have hpi : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1)
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ‖(u : 𝕜)‖ * ‖((Nat.gcdA u p : ℤ) : 𝕜)‖ < 1 := by
    calc _ ≤ ‖(u : 𝕜)‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have h2 : (p : ℝ)⁻¹ * ‖((Nat.gcdB u p : ℤ) : 𝕜)‖ < 1 := by
    calc _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ < 1 := by rw [mul_one]; exact hpi
  exact absurd hle (not_le.2 (max_lt h1 h2))

theorem one_le_mul_norm_natCast₂ {p : ℕ} (hp : p.Prime) (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) {m : ℕ}
    (hm : m ≠ 0) : 1 ≤ (m : ℝ) * ‖(m : 𝕜)‖ := by
  obtain ⟨v, u, hpu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hcop : Nat.Coprime u p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpu)
  have hu0 : u ≠ 0 := by rintro rfl; exact hpu (dvd_zero p)
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hu0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [norm_mul, norm_pow, hpn, norm_natCast_eq_one_of_coprime hp.one_lt hpn hcop, mul_one, inv_pow,
    mul_comm ((p : ℝ) ^ v) (u : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  exact hu1

theorem norm_inv_natCast_add_one_le {p : ℕ} (hp : p.Prime) (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) (j : ℕ) :
    ‖((j : 𝕜) + 1)⁻¹‖ ≤ (j : ℝ) + 1 := by
  have h := one_le_mul_norm_natCast₂ (𝕜 := 𝕜) hp hpn (Nat.succ_ne_zero j)
  push_cast at h
  have hpos : 0 < ‖(j : 𝕜) + 1‖ := by
    by_contra hc
    rw [not_lt] at hc
    have : ((j : ℝ) + 1) * ‖(j : 𝕜) + 1‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  rw [norm_inv]
  calc ‖(j : 𝕜) + 1‖⁻¹ = ‖(j : 𝕜) + 1‖⁻¹ * 1 := by ring
    _ ≤ ‖(j : 𝕜) + 1‖⁻¹ * (((j : ℝ) + 1) * ‖(j : 𝕜) + 1‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (j : ℝ) + 1 := by field_simp

end

theorem exists_hasSum_log_series_norm_le (p : ℕ) [hp : Fact p.Prime] (𝕜 : Type) [NontriviallyNormedField 𝕜]
    [IsUltrametricDist 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [IsUltrametricDist E] [CompleteSpace E] (φ : E →L[𝕜] E)
    (hpn : ‖(p : 𝕜)‖ = (p : ℝ)⁻¹) (hφ : ‖φ‖ ≤ ((p : ℝ) ^ 2)⁻¹) :
    ∃ L : E →L[𝕜] E,
      HasSum (fun j : ℕ => ((-1 : 𝕜) ^ j / ((j : 𝕜) + 1)) • φ ^ (j + 1)) L ∧
      ‖L‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  set q : ℝ := ((p : ℝ) ^ 2)⁻¹ with hq
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hq0 : 0 ≤ q := by positivity
  have hp4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have h2q : 2 * q ≤ 1 / 2 := by
    calc 2 * q = 2 / (p : ℝ) ^ 2 := by rw [hq, div_eq_mul_inv]
      _ ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp4
      _ = 1 / 2 := by norm_num
  set a : ℕ → (E →L[𝕜] E) := fun j => ((-1 : 𝕜) ^ j / ((j : 𝕜) + 1)) • φ ^ (j + 1) with ha
  have hab : ∀ j, ‖a j‖ ≤ q * (2 * q) ^ j := by
    intro j
    have h1 : ‖((-1 : 𝕜) ^ j / ((j : 𝕜) + 1))‖ ≤ (j : ℝ) + 1 := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_inv_natCast_add_one_le hp.out hpn j
    have h2 : ‖φ ^ (j + 1)‖ ≤ q ^ (j + 1) :=
      (norm_pow_le' φ (Nat.succ_pos j)).trans (pow_le_pow_left₀ (norm_nonneg _) hφ _)
    have h3n : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h3 : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast h3n
    calc ‖a j‖ ≤ ‖((-1 : 𝕜) ^ j / ((j : 𝕜) + 1))‖ * ‖φ ^ (j + 1)‖ := norm_smul_le _ _
      _ ≤ ((j : ℝ) + 1) * q ^ (j + 1) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ j * q ^ (j + 1) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = q * (2 * q) ^ j := by rw [mul_pow, pow_succ]; ring
  have hg : Summable (fun j : ℕ => q * (2 * q) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left q
  have hs : Summable a := Summable.of_norm_bounded hg hab
  refine ⟨∑' j, a j, hs.hasSum, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hq0 (fun x => ?_)
  have hx : HasSum (fun j => a j x) ((∑' j, a j) x) := by
    have := hs.hasSum.mapL (ContinuousLinearMap.apply 𝕜 E x)
    simpa using this
  rw [← hx.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun j => ?_)
  have hj : q * (2 * q) ^ j ≤ q := mul_le_of_le_one_right hq0 (pow_le_one₀ (by positivity) (by linarith))
  calc ‖a j x‖ ≤ ‖a j‖ * ‖x‖ := (a j).le_opNorm x
    _ ≤ q * ‖x‖ := mul_le_mul_of_nonneg_right ((hab j).trans hj) (norm_nonneg _)

end AbsoluteGrothendieck
