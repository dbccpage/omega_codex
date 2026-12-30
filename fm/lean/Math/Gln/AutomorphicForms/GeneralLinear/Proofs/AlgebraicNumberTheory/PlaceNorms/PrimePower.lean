import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain RamanujanSelberg Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlaceNormsFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem pp {p1 p2 x y : ℕ} (h1 : p1.Prime) (h2 : p2.Prime) (hx : 1 ≤ x) (h : p1 ^ x = p2 ^ y) :
    p1 = p2 := by
  have : p1 ∣ p2 ^ y := h ▸ dvd_pow_self p1 (by omega)
  exact (Nat.prime_dvd_prime_iff_eq h1 h2).mp (h1.dvd_of_dvd_pow this)

theorem L_exp (x : ℝ) (hx : 0 < x) (u : ℝ) (h : (x : ℂ) ^ (-(u * I)) = 1) :
    ∃ n : ℤ, Real.log x * u = n * (2 * Real.pi) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.exp_eq_one_iff,
    ← Complex.ofReal_log hx.le] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  push_cast
  linarith

theorem log_primePow_incommensurable {p1 p2 a b : ℕ} (h1 : p1.Prime) (h2 : p2.Prime) (hne : p1 ≠ p2) (ha : 1 ≤ a)
    (hb : 1 ≤ b) {u : ℝ} (hu : u ≠ 0) {n1 n2 : ℤ}
    (e1 : Real.log ((p1 ^ a : ℕ) : ℝ) * u = n1 * (2 * Real.pi))
    (e2 : Real.log ((p2 ^ b : ℕ) : ℝ) * u = n2 * (2 * Real.pi)) : False := by
  have hL1 : 0 < Real.log ((p1 ^ a : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow (by omega) h1.one_lt)
  have hL2 : 0 < Real.log ((p2 ^ b : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow (by omega) h2.one_lt)
  have hn1 : n1 ≠ 0 := by
    intro h; apply mul_ne_zero hL1.ne' hu; rw [e1, h]; simp
  have hn2 : n2 ≠ 0 := by
    intro h; apply mul_ne_zero hL2.ne' hu; rw [e2, h]; simp
  have E : ((n2 : ℝ) * Real.log ((p1 ^ a : ℕ) : ℝ)) = (n1 : ℝ) * Real.log ((p2 ^ b : ℕ) : ℝ) := by
    apply mul_right_cancel₀ hu
    linear_combination (n2 : ℝ) * e1 - (n1 : ℝ) * e2
  have E2 := congrArg abs E
  rw [abs_mul, abs_mul, abs_of_pos hL1, abs_of_pos hL2] at E2
  have c1 : ((n1.natAbs : ℕ) : ℝ) = |(n1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have c2 : ((n2.natAbs : ℕ) : ℝ) = |(n2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hlog : Real.log (((p1 ^ (a * n2.natAbs) : ℕ)) : ℝ) = Real.log (((p2 ^ (b * n1.natAbs) : ℕ)) : ℝ) := by
    have l1 : Real.log (((p1 ^ (a * n2.natAbs) : ℕ)) : ℝ) = (n2.natAbs : ℝ) * Real.log ((p1 ^ a : ℕ) : ℝ) := by
      rw [pow_mul, Nat.cast_pow (p1 ^ a) n2.natAbs, Real.log_pow]
    have l2 : Real.log (((p2 ^ (b * n1.natAbs) : ℕ)) : ℝ) = (n1.natAbs : ℝ) * Real.log ((p2 ^ b : ℕ) : ℝ) := by
      rw [pow_mul, Nat.cast_pow (p2 ^ b) n1.natAbs, Real.log_pow]
    rw [l1, l2, c1, c2, E2]
  have key : ((p1 ^ (a * n2.natAbs) : ℕ) : ℝ) = ((p2 ^ (b * n1.natAbs) : ℕ) : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos h1.pos _))
      (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos h2.pos _)) hlog
  have hm2 : 1 ≤ n2.natAbs := Int.natAbs_pos.mpr hn2
  exact hne (pp h1 h2 (Nat.mul_le_mul ha hm2) (by exact_mod_cast key))

variable {k : Type} [Field k] [NumberField k]

theorem one_lt_norm (v : Pl k) : 1 < Ideal.absNorm v.asIdeal := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  omega

theorem exists_place (p : ℕ) (hp : p.Prime) : ∃ v : Pl k, ((p : 𝓞 k)) ∈ v.asIdeal := by
  have hN : 0 < Module.finrank ℤ (𝓞 k) := Module.finrank_pos
  have hne : Ideal.span {(p : 𝓞 k)} ≠ ⊤ := by
    intro h
    have := Ideal.absNorm_span_natCast (S := 𝓞 k) p
    rw [Ideal.absNorm_eq_one_iff.mpr h] at this
    have : 1 < p ^ Module.finrank ℤ (𝓞 k) := Nat.one_lt_pow hN.ne' hp.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨⟨M, hM.isPrime, ?_⟩, hle (Ideal.mem_span_singleton_self _)⟩
  intro hb
  rw [hb] at hle
  exact hp0 (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp hle))

theorem norm_pow (p : ℕ) (hp : p.Prime) (v : Pl k) (hv : (p : 𝓞 k) ∈ v.asIdeal) :
    ∃ a, 1 ≤ a ∧ Ideal.absNorm v.asIdeal = p ^ a := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℤ (𝓞 k) := by
    rw [← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hv)
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨a, ?_, ha⟩
  rcases Nat.eq_zero_or_pos a with h | h
  · have := one_lt_norm v
    rw [ha, h, pow_zero] at this
    omega
  · exact h

end GeneralLinearForms.Proofs₂.PlaceNormsFirst
