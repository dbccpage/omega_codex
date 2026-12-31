import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity WithZero
noncomputable section

variable {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {K : Type} [Field K] [Algebra k K]
  {w : Valuation K (WithZero (Multiplicative ℤ))}

theorem eq_zero_of_forall_dvd_coprime_mul {t : ℤ} (H : ∀ B : ℕ, ∃ M h : ℕ, B < M ∧ Nat.Coprime h M ∧ (M : ℤ) ∣ h * t) : t = 0 := by
  obtain ⟨M, h, h1, h2, h3⟩ := H t.natAbs
  have h4 : (M : ℤ) ∣ t := (Nat.isCoprime_iff_coprime.2 h2.symm).dvd_of_dvd_mul_left h3
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4 (by simpa using h1)

theorem withZero_eq_one_of_log_eq_zero {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (h : log x = 0) : x = 1 := by
  rw [← exp_log hx, h, exp_zero]

theorem valuation_lt_one_iff_mem_asIdeal (hI : Imm v K w) (a : 𝓞 k) : w (algebraMap k K (a : k)) < 1 ↔ a ∈ v.asIdeal := by
  rw [hI.1]; exact HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) v a

theorem two_le_absNorm_asIdeal₂ (v : HeightOneSpectrum (𝓞 k)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  omega

theorem valuation_absNorm_lt_one (hI : Imm v K w) : w ((Ideal.absNorm v.asIdeal : ℕ) : K) < 1 := by
  have e : ((Ideal.absNorm v.asIdeal : ℕ) : K) =
      algebraMap k K (((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 k) : k) := by simp
  rw [e, valuation_lt_one_iff_mem_asIdeal hI]; exact Ideal.absNorm_mem v.asIdeal

theorem fermat_pow_sub_one_mem_asIdeal (v : HeightOneSpectrum (𝓞 k)) (a : 𝓞 k) (ha : a ∉ v.asIdeal) (M : ℕ)
    (hM : M + 1 = Ideal.absNorm v.asIdeal) : a ^ M - 1 ∈ v.asIdeal := by
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 k ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have h0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := FiniteField.pow_card_sub_one_eq_one _ h0
  rw [hc, ← hM, Nat.add_sub_cancel, ← map_pow] at h1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]

theorem fermat_valuation_pow_sub_one_lt_one (hI : Imm v K w) {U : K} (hU : w U = 1) {M : ℕ} (hM : M + 1 = Ideal.absNorm v.asIdeal) :
    w (U ^ M - 1) < 1 := by
  obtain ⟨a, ha⟩ := hI.2 U hU.le
  set A := algebraMap k K (a : k) with hA
  have hwa : w A = 1 :=
    (Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hU]; exact ha)).trans hU
  have hna : a ∉ v.asIdeal := by rw [← valuation_lt_one_iff_mem_asIdeal hI, ← hA, hwa]; exact lt_irrefl 1
  have h1 := (valuation_lt_one_iff_mem_asIdeal hI _).2 (fermat_pow_sub_one_mem_asIdeal v a hna M hM)
  have e1 : algebraMap k K (((a ^ M - 1 : 𝓞 k)) : k) = A ^ M - 1 := by simp [hA]
  rw [e1] at h1
  have e : U ^ M - 1 = (∑ i ∈ Finset.range M, U ^ i * A ^ (M - 1 - i)) * (U - A) + (A ^ M - 1) := by
    rw [geom_sum₂_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h1)
  rw [Valuation.map_mul]
  have hs : w (∑ i ∈ Finset.range M, U ^ i * A ^ (M - 1 - i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hU, hwa]; simp
  calc _ ≤ 1 * w (U - A) := by gcongr
    _ < 1 := by rw [one_mul]; exact ha

theorem le_exp_neg_one_of_lt_one₂ {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ exp (-1) := by
  have := (lt_mul_exp_iff_le (x := x) (y := exp (-1)) exp_ne_zero).1
  rw [← exp_add] at this; simpa using this h

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
