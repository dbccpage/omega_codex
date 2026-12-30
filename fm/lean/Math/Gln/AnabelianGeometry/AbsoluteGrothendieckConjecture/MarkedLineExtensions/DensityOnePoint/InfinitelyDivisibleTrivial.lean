import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ValuesAndResidues

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {K : Type} [Field K] [Algebra k K]
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem valuation_pow_sub_one_lt_one {t : K} (ht : w (t - 1) < 1) (i : ℕ) : w (t ^ i - 1) < 1 := by
  have hw : w t = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : K)) (y := t) (by rwa [map_one])
    rwa [map_one] at this
  induction i with
  | zero => simp
  | succ n ih =>
    have e : t ^ (n + 1) - 1 = t * (t ^ n - 1) + (t - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ht)
    rwa [Valuation.map_mul, hw, one_mul]

theorem valuation_pow_absNorm_sub_one_le (hI : Imm v K w) {t : K} (ht : w (t - 1) < 1) :
    w (t ^ Ideal.absNorm v.asIdeal - 1) ≤ w (t - 1) * exp (-1) := by
  set q := Ideal.absNorm v.asIdeal with hq
  have hs : w (∑ i ∈ Finset.range q, t ^ i) < 1 := by
    have e : ∑ i ∈ Finset.range q, t ^ i = ∑ i ∈ Finset.range q, (t ^ i - 1) + (q : K) := by
      simp [Finset.sum_sub_distrib]
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (w.map_sum_lt one_ne_zero fun i _ => valuation_pow_sub_one_lt_one ht i) (valuation_absNorm_lt_one hI))
  rw [← geom_sum_mul, Valuation.map_mul, mul_comm]
  have := le_exp_neg_one_of_lt_one₂ hs
  gcongr

theorem eq_one_of_forall_exists_pow (hI : Imm v K w) {u : K} (hu : u ≠ 0) (H : ∀ M : ℕ+, ∃ z : K, u = z ^ (M : ℕ)) : u = 1 := by
  set q := Ideal.absNorm v.asIdeal with hq
  have hq2 : 2 ≤ q := two_le_absNorm_asIdeal₂ v
  have hwu0 : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu
  have hdiv : ∀ M : ℕ+, ((M : ℕ) : ℤ) ∣ log (w u) := by
    intro M; obtain ⟨z, hz⟩ := H M
    refine ⟨log (w z), ?_⟩
    rw [hz, map_pow, log_pow, nsmul_eq_mul]
  have hl : log (w u) = 0 := by
    obtain ⟨c, hc⟩ := hdiv ⟨(log (w u)).natAbs + 1, by omega⟩
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨c, hc⟩
      (by show _ < ((((log (w u)).natAbs + 1 : ℕ) : ℤ)).natAbs; rw [Int.natAbs_natCast]; omega)
  have hwu : w u = 1 := withZero_eq_one_of_log_eq_zero hwu0 hl
  have hroot : ∀ (M : ℕ+) (z : K), u = z ^ (M : ℕ) → w z = 1 := by
    intro M z hz
    have hz0 : w z ≠ 0 := by
      rintro h; apply hwu0; rw [hz, map_pow, h, zero_pow M.ne_zero]
    have h2 : (M : ℕ) • log (w z) = 0 := by rw [← log_pow, ← map_pow, ← hz, hwu, log_one]
    refine withZero_eq_one_of_log_eq_zero hz0 ?_
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast M.ne_zero)
  have hb : ∀ a : ℕ, w (u - 1) ≤ exp (-((a : ℤ) + 1)) := by
    intro a
    obtain ⟨z, hz⟩ := H ⟨(q - 1) * q ^ a, Nat.mul_pos (by omega) (pow_pos (by omega) a)⟩
    have hwz := hroot _ z hz
    set s := z ^ (q - 1) with hsd
    have hs : w (s - 1) < 1 := fermat_valuation_pow_sub_one_lt_one hI hwz (by omega)
    have key : ∀ b : ℕ, w (s ^ q ^ b - 1) ≤ exp (-((b : ℤ) + 1)) := by
      intro b
      induction b with
      | zero => simpa using le_exp_neg_one_of_lt_one₂ hs
      | succ n ih =>
        have hlt : w (s ^ q ^ n - 1) < 1 :=
          lt_of_le_of_lt ih (by rw [← exp_zero (M := ℤ), exp_lt_exp]; omega)
        rw [pow_succ, pow_mul]
        calc _ ≤ w (s ^ q ^ n - 1) * exp (-1) := valuation_pow_absNorm_sub_one_le hI hlt
          _ ≤ exp (-((n : ℤ) + 1)) * exp (-1) := by gcongr
          _ = _ := by rw [← exp_add]; congr 1
    have e : u = s ^ q ^ a := by rw [hz, hsd, ← pow_mul]; rfl
    rw [e]; exact key a
  by_contra hne
  have h0 : w (u - 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_exp_neg_natCast_lt h0
  have := lt_of_lt_of_le hn (hb n)
  rw [exp_lt_exp] at this
  omega

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
